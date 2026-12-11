"""
Exact & Verified General Directed Graph Optimal Vertex Partitioning Solver
(MathOverflow #84305 / Left to Solve `mo-84305` — General Cyclic Digraph Extension).

Overview
--------
This module generalizes the 2-core rooted-tree dynamic programming solver
(`tree_partition_dp.py`) to **arbitrary weighted directed graphs** D = (V, E, w)
supporting:
  - Directed cycles, reconvergent DAGs, multiple sources and sinks;
  - Independent antiparallel (bidirectional) arc weights w(u, v), w(v, u) >= 0;
  - Arbitrary non-negative self-loops w(v, v) >= 0;
  - Disconnected components, isolated vertices, zero/integer/rational/floating-point weights;
  - Both free-cluster-count set partitions P in Pi(V) (Bell number B_n space) and
    capacity-constrained k-way core mappings P : V -> {0, ..., k-1} (k >= 2).

Certified Exact Arithmetic Guarantee
------------------------------------
All finite `float` and `Fraction` inputs (arc weights, vertex multicast weights, and
resolution parameter `gamma`) are converted internally via `fractions.Fraction` to their
exact rational values (`tie_tol = 0`, `eps = 0`). Consequently:
  - Branch-and-Bound upper/lower bounds are 100% certified admissible without floating-point
    over-pruning at large dynamic ranges (e.g. 1e16 + 1 vs 1e16) or sub-1e-12 scales;
  - Dinic max-flow / min-cut residual extraction preserves arbitrarily small positive capacities;
  - Direct off-diagonal summation eliminates catastrophic cancellation from large self-loops;
  - Every returned `optimal_value` / `optimal_cost` (and exact rational `exact_value` /
    `exact_cost`) is guaranteed consistent with the returned partition or mapping.

Implemented Mathematical Formulations & Exact Algorithms
--------------------------------------------------------
1. Structural Decompositions & Exact Thresholds:
   - Weak Connected Components P_WCC(D) (finest zero-cut partition).
   - Iterative Tarjan Strongly Connected Components P_SCC(D) in topological condensation
     order (finest zero-feedback acyclic-quotient ordered partition; stack-safe for large n).
   - Exact Directed CPM Phase-Transition Thresholds (gamma_min(D), gamma_max(D)).

2. Free-k Cohesion-vs-Coupling Optimization over Set Partitions Pi(V):
   - (A1) Directed Correlation Clustering / Constant Potts Model (CPM):
         Phi_CPM(P; gamma) = sum_{C in P} (W_in(C) - gamma * |C| * (|C| - 1))
     Solved in exact arithmetic via closed-form phase-transition fast paths, WCC additive
     decomposition (for gamma > 0), warm-start greedy + local refinement, and admissible
     pairwise-affinity Branch-and-Bound, plus exact Traag equilibrium certificate verification.
   - (A2) Leicht-Newman Directed Modularity:
         Q_dir(P) = (1 / m) * sum_{C in P} sum_{u, v in C} (w(u, v) - d_u^+ d_v^- / m)
     Solved in exact rational arithmetic via pairwise modularity-matrix Branch-and-Bound.
   - (A3) Software-Modularization Metrics (Mancoridis Bunch Basic MQ & Turbo-MQ):
     Exact evaluators demonstrating the Weak-Component Merging Pathology of Basic MQ_1998.

3. Capacity-Constrained k-Way Directed Cut & Out-Star Hypergraph Multicast Cut:
   - Unifies three general-digraph objectives under integer block capacities |P^{-1}(i)| <= B_i:
     * `multicast_conn`: sum_v r_v * (|{P(u) : u in {v} U N^+(v)}| - 1)
     * `multicast_exit`: sum_v r_v * 1{exists u in N^+(v) : P(u) != P(v)}
       (Both coincide identically with `goal.md` / `tree_partition_dp.py` at k = 2!)
     * `edge_cut`:       sum_{u != v, P(u) != P(v)} w(u, v)
   - Exact Polynomial-Time Island: Lawler auxiliary network + exact-rational Dinic s-t max-flow
     for unconstrained terminal-separated out-star multicast min-cut on cyclic digraphs.
   - Iterative Bounded-Treewidth XP Nice-Tree-Decomposition Dynamic Programming on the
     bipartite out-star incidence graph I(D) (multicast) or support graph G_sym(D) (edge-cut),
     running in O(|T| * (w + k) * max(k, 4^k)^{w+1} * prod_{c=0}^{k-2} (min(n, B_c) + 1)^2)
     exact arithmetic operations when heuristic min-fill width <= `max_tw` and within state budget.
   - General Exact Branch-and-Bound with capacity-spill & cut lower-bound pruning.

4. Built-in Exhaustive & Adversarial Cross-Validation (`python general_digraph_solver.py`):
   - Bell-number B_n exhaustive set-partition verification on n = 1..9 cyclic digraphs,
     tournaments, SCC-DAGs, bidirected cliques, reconvergent diamonds, and disconnected digraphs.
   - k^n exhaustive assignment verification for k = 2, 3, 4 across all 3 cut modes, plus
     adversarial float-scale, Dinic sub-epsilon, large-n iterative Nice-TD (n = 1100), and
     giant-integer (10^400) regression tests with 0 mismatches.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import random
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple, Union

Number = Union[int, float, Fraction]
ExactNumber = Union[int, Fraction]
SetPartition = Tuple[Tuple[int, ...], ...]  # Canonical sorted tuple of non-empty sorted blocks


# ============================================================================
# 0. Strict Validation & Exact Rational Conversion Helpers
# ============================================================================


def _validate_and_to_exact(
    val: Number,
    name: str,
    allow_negative: bool = False,
) -> ExactNumber:
    """Validate a numeric parameter (rejecting bool, NaN, +/-inf) and convert to int or Fraction."""
    if isinstance(val, bool):
        raise TypeError(f"{name} must be a real number (int, float, or Fraction), not bool.")
    if isinstance(val, int):
        if not allow_negative and val < 0:
            raise ValueError(f"{name} must be non-negative, got {val}.")
        return val
    if isinstance(val, Fraction):
        if not allow_negative and val < 0:
            raise ValueError(f"{name} must be non-negative, got {val}.")
        return val
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"{name} must be finite (not NaN or inf), got {val!r}.")
        if not allow_negative and val < 0.0:
            raise ValueError(f"{name} must be non-negative, got {val!r}.")
        return Fraction(val)
    raise TypeError(
        f"{name} must be int, float, or Fraction, got {type(val).__name__}."
    )


def _validate_capacities(capacities: Sequence[int]) -> Tuple[int, ...]:
    """Strictly validate integer block capacities B_0, ..., B_{k-1} >= 0 with k >= 2."""
    k = len(capacities)
    if k < 2:
        raise ValueError(f"Number of blocks k must be >= 2, got {k}.")
    cleaned: List[int] = []
    for idx, b in enumerate(capacities):
        if not isinstance(b, int) or isinstance(b, bool):
            raise TypeError(
                f"Capacity capacities[{idx}] must be an integer, got {b!r} ({type(b).__name__})."
            )
        if b < 0:
            raise ValueError(f"Capacity capacities[{idx}] must be non-negative, got {b}.")
        cleaned.append(b)
    return tuple(cleaned)


def _safe_float_or_exact(exact_val: ExactNumber) -> Number:
    """
    Convert an exact int/Fraction to IEEE-754 float when finite in float64;
    if float conversion overflows (> ~1.8e308), preserve exact int (when denominator == 1)
    or exact Fraction rather than raising OverflowError or returning +/-inf.
    """
    try:
        f = float(exact_val)
    except OverflowError:
        if isinstance(exact_val, Fraction):
            return exact_val.numerator if exact_val.denominator == 1 else exact_val
        return int(exact_val)
    if not math.isfinite(f) or (f == 0.0 and exact_val != 0):
        if isinstance(exact_val, Fraction):
            return exact_val.numerator if exact_val.denominator == 1 else exact_val
        return int(exact_val)
    return f


def _format_number(
    exact_val: ExactNumber,
    as_int: bool,
    as_fraction: bool,
) -> Number:
    """Convert an internal exact int/Fraction back to the caller's numeric domain safely."""
    if as_int:
        return int(exact_val)
    if as_fraction:
        return Fraction(exact_val)
    return _safe_float_or_exact(exact_val)


# ============================================================================
# 1. Core General Digraph Representation
# ============================================================================


class GeneralDigraph:
    """
    General weighted directed graph D = (V, E, w) on V = {0, ..., n-1}.

    Allows:
      - Directed cycles and reconvergent paths,
      - Independent antiparallel weights w[u][v] >= 0 and w[v][u] >= 0,
      - Self-loops w[v][v] >= 0,
      - Non-negative source multicast weights r[v] >= 0.

    Stores both caller-domain weights (`self.w`, `self.r`) and exact `int`/`Fraction`
    representations (`self.w_exact`, `self.r_exact`), computing `w_off` directly from
    off-diagonal entries u != v so large self-loops never cause catastrophic cancellation.
    """

    def __init__(
        self,
        n: int,
        arcs: Optional[Sequence[Tuple[int, int, Number]]] = None,
        adj_matrix: Optional[Sequence[Sequence[Number]]] = None,
        vertex_weights: Optional[Sequence[Number]] = None,
        *,
        _domain_flags: Optional[Tuple[bool, bool]] = None,
    ) -> None:
        if not isinstance(n, int) or isinstance(n, bool) or n <= 0:
            raise ValueError(f"Number of vertices n must be a positive integer, got {n!r}.")
        self.n: int = n

        if adj_matrix is not None and arcs is not None:
            raise ValueError("Specify at most one of `arcs` or `adj_matrix`.")

        raw_vals: List[Number] = []
        if adj_matrix is not None:
            if len(adj_matrix) != n or any(len(row) != n for row in adj_matrix):
                raise ValueError(f"adj_matrix must have shape ({n}, {n}).")
            for u in range(n):
                for v in range(n):
                    val = adj_matrix[u][v]
                    _validate_and_to_exact(val, f"w({u}, {v})", allow_negative=False)
                    raw_vals.append(val)
        elif arcs is not None:
            for u, v, val in arcs:
                if (
                    not isinstance(u, int)
                    or isinstance(u, bool)
                    or not isinstance(v, int)
                    or isinstance(v, bool)
                ):
                    raise TypeError(f"Arc endpoints ({u!r}, {v!r}) must be integers.")
                if not (0 <= u < n and 0 <= v < n):
                    raise ValueError(f"Arc endpoint ({u}, {v}) out of range [0, {n - 1}].")
                _validate_and_to_exact(val, f"w({u}, {v})", allow_negative=False)
                raw_vals.append(val)

        if vertex_weights is not None:
            if len(vertex_weights) != n:
                raise ValueError(f"vertex_weights length {len(vertex_weights)} != n ({n}).")
            for v, rv in enumerate(vertex_weights):
                _validate_and_to_exact(rv, f"r[{v}]", allow_negative=False)
                raw_vals.append(rv)

        if _domain_flags is not None:
            self.is_exact_int, self.has_fraction_input = _domain_flags
        else:
            self.is_exact_int = all(
                isinstance(x, int) and not isinstance(x, bool) for x in raw_vals
            )
            self.has_fraction_input = (not self.is_exact_int) and all(
                isinstance(x, (int, Fraction)) and not isinstance(x, bool) for x in raw_vals
            )
        exact_zero: ExactNumber = 0 if self.is_exact_int else Fraction(0)

        self.w_exact: List[List[ExactNumber]] = [[exact_zero] * n for _ in range(n)]
        if adj_matrix is not None:
            for u in range(n):
                for v in range(n):
                    ev = _validate_and_to_exact(adj_matrix[u][v], f"w({u}, {v})")
                    self.w_exact[u][v] = int(ev) if self.is_exact_int else Fraction(ev)
        elif arcs is not None:
            for u, v, val in arcs:
                ev = _validate_and_to_exact(val, f"w({u}, {v})")
                cev: ExactNumber = int(ev) if self.is_exact_int else Fraction(ev)
                self.w_exact[u][v] = self.w_exact[u][v] + cev

        if vertex_weights is None:
            exact_one: ExactNumber = 1 if self.is_exact_int else Fraction(1)
            self.r_exact: Tuple[ExactNumber, ...] = tuple(exact_one for _ in range(n))
        else:
            self.r_exact = tuple(
                int(_validate_and_to_exact(rv, f"r[{idx}]"))
                if self.is_exact_int
                else Fraction(_validate_and_to_exact(rv, f"r[{idx}]"))
                for idx, rv in enumerate(vertex_weights)
            )

        # Caller-domain views
        self.w: List[List[Number]] = [
            [
                _format_number(self.w_exact[u][v], self.is_exact_int, self.has_fraction_input)
                for v in range(n)
            ]
            for u in range(n)
        ]
        self.r: Tuple[Number, ...] = tuple(
            _format_number(rv, self.is_exact_int, self.has_fraction_input)
            for rv in self.r_exact
        )

        self.out_neighbors_strict: Tuple[Tuple[int, ...], ...] = tuple(
            tuple(v for v in range(n) if v != u and self.w_exact[u][v] > 0) for u in range(n)
        )
        self.in_neighbors_strict: Tuple[Tuple[int, ...], ...] = tuple(
            tuple(u for u in range(n) if u != v and self.w_exact[u][v] > 0) for v in range(n)
        )
        self.out_strength_exact: Tuple[ExactNumber, ...] = tuple(
            sum(self.w_exact[u], exact_zero) for u in range(n)
        )
        self.in_strength_exact: Tuple[ExactNumber, ...] = tuple(
            sum((self.w_exact[u][v] for u in range(n)), exact_zero) for v in range(n)
        )
        self.w_loop_exact: ExactNumber = sum(
            (self.w_exact[v][v] for v in range(n)), exact_zero
        )
        # Compute w_off_exact DIRECTLY from off-diagonal entries u != v (zero cancellation!)
        self.w_off_exact: ExactNumber = sum(
            (self.w_exact[u][v] for u in range(n) for v in range(n) if u != v),
            exact_zero,
        )
        self.w_tot_exact: ExactNumber = self.w_loop_exact + self.w_off_exact

        self.out_strength: Tuple[Number, ...] = tuple(
            _format_number(x, self.is_exact_int, self.has_fraction_input)
            for x in self.out_strength_exact
        )
        self.in_strength: Tuple[Number, ...] = tuple(
            _format_number(x, self.is_exact_int, self.has_fraction_input)
            for x in self.in_strength_exact
        )
        self.w_loop: Number = _format_number(
            self.w_loop_exact, self.is_exact_int, self.has_fraction_input
        )
        self.w_off: Number = _format_number(
            self.w_off_exact, self.is_exact_int, self.has_fraction_input
        )
        self.w_tot: Number = _format_number(
            self.w_tot_exact, self.is_exact_int, self.has_fraction_input
        )

    @classmethod
    def from_unweighted_edges(
        cls,
        n: int,
        edges: Iterable[Tuple[int, int]],
        vertex_weights: Optional[Sequence[Number]] = None,
        deduplicate: bool = True,
    ) -> "GeneralDigraph":
        edge_iter = set(edges) if deduplicate else list(edges)
        arcs = [(u, v, 1) for (u, v) in edge_iter]
        return cls(n=n, arcs=arcs, vertex_weights=vertex_weights)

    def induced_subgraph(self, vertices: Sequence[int]) -> "GeneralDigraph":
        """
        Build the induced sub-digraph on pairwise-distinct `vertices` directly from
        `self.w_exact` and `self.r_exact` (100% lossless even when parallel float arcs
        sum past 2^53) while preserving caller-domain formatting flags.
        """
        verts = list(vertices)
        k = len(verts)
        if k == 0:
            raise ValueError("induced_subgraph requires at least one vertex.")
        seen_v: Set[int] = set()
        for v in verts:
            if not isinstance(v, int) or isinstance(v, bool):
                raise TypeError(f"Vertex index must be an integer, got {v!r}.")
            if not (0 <= v < self.n):
                raise ValueError(f"Vertex index {v} out of range [0, {self.n - 1}].")
            if v in seen_v:
                raise ValueError(f"Duplicate vertex {v} in induced_subgraph.")
            seen_v.add(v)
        sub_mat_exact = [[self.w_exact[u][v] for v in verts] for u in verts]
        sub_r_exact = [self.r_exact[u] for u in verts]
        return GeneralDigraph(
            n=k,
            adj_matrix=sub_mat_exact,
            vertex_weights=sub_r_exact,
            _domain_flags=(self.is_exact_int, self.has_fraction_input),
        )


# ============================================================================
# 2. Canonical Partition Utilities & Bell-Number Enumeration
# ============================================================================


def canonicalize_partition(blocks: Iterable[Iterable[int]], n: int) -> SetPartition:
    """
    Validate and canonicalize a set partition of {0, ..., n-1}:
      - Each block is non-empty and sorted ascending;
      - Blocks are sorted ascending by their minimum element (matching RGS order);
      - Blocks are pairwise disjoint and cover {0, ..., n-1}.
    """
    cleaned: List[Tuple[int, ...]] = []
    seen: Set[int] = set()
    for blk in blocks:
        tup = tuple(sorted(blk))
        if not tup:
            raise ValueError("Set partition Pi(V) cannot contain empty blocks.")
        for v in tup:
            if not (0 <= v < n):
                raise ValueError(f"Vertex {v} out of range [0, {n - 1}].")
            if v in seen:
                raise ValueError(f"Vertex {v} appears in multiple blocks.")
            seen.add(v)
        cleaned.append(tup)
    if len(seen) != n:
        raise ValueError(f"Partition covers {len(seen)} vertices, expected {n}.")
    cleaned.sort(key=lambda b: b[0])
    return tuple(cleaned)


def partition_to_rgs(partition: SetPartition, n: int) -> Tuple[int, ...]:
    """Convert a canonical SetPartition to its Restricted Growth String (RGS)."""
    rgs = [0] * n
    for label, blk in enumerate(partition):
        for v in blk:
            rgs[v] = label
    return tuple(rgs)


def rgs_to_partition(rgs: Sequence[int]) -> SetPartition:
    """Convert a Restricted Growth String (or arbitrary labeling) to canonical SetPartition."""
    n = len(rgs)
    by_label: Dict[int, List[int]] = {}
    for v, lbl in enumerate(rgs):
        by_label.setdefault(lbl, []).append(v)
    return canonicalize_partition(by_label.values(), n)


def enumerate_set_partitions(n: int) -> Iterable[SetPartition]:
    """
    Exhaustively enumerate all B_n set partitions of {0, ..., n-1} in canonical
    lexicographic Restricted Growth String (RGS) order (purely iterative, zero recursion):
      - First yielded: ((0, 1, ..., n-1),)  [RGS (0, 0, ..., 0)]
      - Last yielded:  ((0,), (1,), ..., (n-1,))  [RGS (0, 1, ..., n-1)]
    """
    if n <= 0:
        raise ValueError("n must be >= 1.")
    rgs = [0] * n
    stack: List[List[int]] = [[1, 0, 0]]
    while stack:
        frame = stack[-1]
        idx, curr_max, next_c = frame[0], frame[1], frame[2]
        if idx == n:
            blocks: List[List[int]] = [[] for _ in range(curr_max + 1)]
            for v, c in enumerate(rgs):
                blocks[c].append(v)
            yield tuple(tuple(b) for b in blocks)
            stack.pop()
            continue
        if next_c <= curr_max + 1:
            frame[2] = next_c + 1
            rgs[idx] = next_c
            new_max = curr_max + 1 if next_c == curr_max + 1 else curr_max
            stack.append([idx + 1, new_max, 0])
        else:
            stack.pop()


# ============================================================================
# 3. Structural Decompositions: WCC, Iterative Tarjan SCC & Thresholds
# ============================================================================


def weak_connected_components(digraph: GeneralDigraph) -> SetPartition:
    """
    Return the weak connected component partition P_WCC(D), i.e., connected
    components of the symmetrized support {(u, v) : u != v and w(u, v) + w(v, u) > 0}.
    """
    n = digraph.n
    visited = [False] * n
    comps: List[List[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        comp: List[int] = []
        q = deque([start])
        visited[start] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for v in digraph.out_neighbors_strict[u]:
                if not visited[v]:
                    visited[v] = True
                    q.append(v)
            for v in digraph.in_neighbors_strict[u]:
                if not visited[v]:
                    visited[v] = True
                    q.append(v)
        comps.append(sorted(comp))
    return canonicalize_partition(comps, n)


def strongly_connected_components_topological(
    digraph: GeneralDigraph,
) -> Tuple[Tuple[int, ...], ...]:
    """
    Compute Tarjan's Strongly Connected Components (SCCs) iteratively in topological
    condensation order (C_0, C_1, ..., C_{k-1}) such that W(C_i, C_j) == 0 for all i > j.
    Stack-based (recursion-free) so arbitrary path depths n >> 1000 never overflow.
    """
    n = digraph.n
    index_counter = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    tarjan_stack: List[int] = []
    sccs_reverse_topo: List[Tuple[int, ...]] = []

    for start in range(n):
        if indices[start] != -1:
            continue
        indices[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        tarjan_stack.append(start)
        on_stack[start] = True

        call_stack: List[Tuple[int, int]] = [(start, 0)]
        while call_stack:
            v, nb_idx = call_stack[-1]
            out_nb = digraph.out_neighbors_strict[v]
            if nb_idx < len(out_nb):
                call_stack[-1] = (v, nb_idx + 1)
                u = out_nb[nb_idx]
                if indices[u] == -1:
                    indices[u] = index_counter
                    lowlink[u] = index_counter
                    index_counter += 1
                    tarjan_stack.append(u)
                    on_stack[u] = True
                    call_stack.append((u, 0))
                elif on_stack[u]:
                    if indices[u] < lowlink[v]:
                        lowlink[v] = indices[u]
            else:
                call_stack.pop()
                if call_stack:
                    parent_v = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent_v]:
                        lowlink[parent_v] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp: List[int] = []
                    while True:
                        w_node = tarjan_stack.pop()
                        on_stack[w_node] = False
                        comp.append(w_node)
                        if w_node == v:
                            break
                    sccs_reverse_topo.append(tuple(sorted(comp)))

    return tuple(reversed(sccs_reverse_topo))


def compute_in_out_weights(
    digraph: GeneralDigraph, partition: SetPartition
) -> Tuple[Number, Number, Number]:
    """
    Return (W_in_total, W_in_off_diag, W_out) for a set partition P of V.
    Computed in exact int/Fraction arithmetic directly from off-diagonal entries
    so large self-loops never induce catastrophic cancellation (W_out >= 0 always).
    """
    canonicalize_partition(partition, digraph.n)
    we = digraph.w_exact
    exact_zero: ExactNumber = 0 if digraph.is_exact_int else Fraction(0)
    w_in_off_ex: ExactNumber = exact_zero
    for blk in partition:
        for u in blk:
            row = we[u]
            for v in blk:
                if u != v:
                    w_in_off_ex = w_in_off_ex + row[v]
    w_in_tot_ex: ExactNumber = digraph.w_loop_exact + w_in_off_ex
    w_out_ex: ExactNumber = digraph.w_off_exact - w_in_off_ex
    return (
        _format_number(w_in_tot_ex, digraph.is_exact_int, digraph.has_fraction_input),
        _format_number(w_in_off_ex, digraph.is_exact_int, digraph.has_fraction_input),
        _format_number(w_out_ex, digraph.is_exact_int, digraph.has_fraction_input),
    )


def cpm_phase_thresholds_exact(
    digraph: GeneralDigraph,
    as_fraction: bool = False,
) -> Tuple[Number, Number]:
    """
    Compute exact Directed CPM phase-transition thresholds (gamma_min(D), gamma_max(D))
    in exact Fraction arithmetic for n >= 2 (for n == 1, returns (0, 0)):
      gamma_min(D) = min_{empty != S != V} [W(S, V\\S) + W(V\\S, S)] / [2 |S| (n - |S|)]
      gamma_max(D) = max_{0 <= u < v < n} [w(u, v) + w(v, u)] / 2
    Returns floats by default (falling back to exact int/Fraction if > ~1.8e308),
    or exact `Fraction` pairs when `as_fraction=True`.
    Note: Exact subset sweep for gamma_min requires n <= 20.
    """
    n = digraph.n
    if n == 1:
        return (Fraction(0), Fraction(0)) if as_fraction else (0.0, 0.0)
    if n > 20:
        raise ValueError("Exact subset sweep for gamma_min(D) is intended for n <= 20.")

    we = digraph.w_exact
    sym: List[List[Fraction]] = [[Fraction(0)] * n for _ in range(n)]
    gamma_max = Fraction(0)
    half = Fraction(1, 2)
    for u in range(n):
        for v in range(u + 1, n):
            sv = Fraction(we[u][v] + we[v][u])
            sym[u][v] = sv
            sym[v][u] = sv
            if half * sv > gamma_max:
                gamma_max = half * sv

    gamma_min: Optional[Fraction] = None
    limit = (1 << (n - 1)) - 1
    for sub in range(limit):
        full_mask = 1 | (sub << 1)
        s_verts = [u for u in range(n) if (full_mask >> u) & 1]
        t_verts = [u for u in range(n) if not ((full_mask >> u) & 1)]
        cut_sym = Fraction(0)
        for u in s_verts:
            row = sym[u]
            for v in t_verts:
                cut_sym += row[v]
        ratio = cut_sym / Fraction(2 * len(s_verts) * len(t_verts))
        if gamma_min is None or ratio < gamma_min:
            gamma_min = ratio

    assert gamma_min is not None
    if as_fraction:
        return gamma_min, gamma_max
    return _safe_float_or_exact(gamma_min), _safe_float_or_exact(gamma_max)


# ============================================================================
# 4. Cohesion-vs-Coupling Objectives & Exact Set-Partition Solvers (Pi(V))
# ============================================================================


@dataclass(frozen=True)
class SetPartitionResult:
    optimal_value: Number
    partition: SetPartition
    num_clusters: int
    rgs: Tuple[int, ...]
    search_nodes: int = 0
    exact_value: Optional[ExactNumber] = None


def _cpm_objective_exact(
    digraph: GeneralDigraph,
    partition: SetPartition,
    gamma_exact: ExactNumber,
    include_self_loops: bool,
    use_int: bool,
) -> ExactNumber:
    total: ExactNumber = 0 if use_int else Fraction(0)
    we = digraph.w_exact
    for blk in partition:
        sz = len(blk)
        w_blk: ExactNumber = 0 if use_int else Fraction(0)
        for u in blk:
            row = we[u]
            for v in blk:
                if u != v or include_self_loops:
                    w_blk = w_blk + row[v]
        if use_int:
            total = int(total) + (int(w_blk) - int(gamma_exact) * sz * (sz - 1))
        else:
            total = Fraction(total) + (Fraction(w_blk) - Fraction(gamma_exact) * sz * (sz - 1))
    return total


def cpm_objective(
    digraph: GeneralDigraph,
    partition: SetPartition,
    gamma: Number,
    include_self_loops: bool = False,
    as_exact: bool = False,
) -> Number:
    """
    Evaluate Directed Constant Potts Model (CPM) objective in exact arithmetic:
      Phi_CPM(P; gamma) = sum_{C in P} (W_C - gamma * |C| * (|C| - 1)),
    where W_C = sum_{u != v in C} w(u, v) when include_self_loops=False (default),
    or W_C = sum_{u, v in C} w(u, v) when include_self_loops=True (adds constant W_loop(D)).
    """
    gamma_ex = _validate_and_to_exact(gamma, "gamma", allow_negative=True)
    use_int = digraph.is_exact_int and isinstance(gamma_ex, int)
    as_frac = as_exact or (
        digraph.has_fraction_input and isinstance(gamma, (int, Fraction))
    )
    exact_val = _cpm_objective_exact(
        digraph, partition, gamma_ex, include_self_loops=include_self_loops, use_int=use_int
    )
    if as_exact:
        return exact_val
    return _format_number(exact_val, use_int, as_frac)


def verify_cpm_certificate(
    digraph: GeneralDigraph,
    partition: SetPartition,
    gamma: Number,
    tol: float = 0.0,
) -> Tuple[bool, bool]:
    """
    Check Traag's two necessary local equilibrium conditions for a CPM maximizer
    in exact int/Fraction arithmetic (`tol = 0.0` default):
      1. Internal gamma-cohesion: For every block C in P and every non-trivial split
         C = S U T (S, T != empty), W(S, T) + W(T, S) >= 2 * gamma * |S| * |T|.
      2. External gamma-loose-coupling: For every pair of distinct blocks C != D in P,
         W(C, D) + W(D, C) <= 2 * gamma * |C| * |D|.
    Returns (is_cohesive, is_loosely_coupled).
    """
    gamma_ex = _validate_and_to_exact(gamma, "gamma", allow_negative=True)
    tol_ex = _validate_and_to_exact(tol, "tol", allow_negative=False)
    we = digraph.w_exact

    # 1. Internal split cohesion check
    is_cohesive = True
    for blk in partition:
        m = len(blk)
        if m <= 1:
            continue
        if m > 18:
            raise ValueError("Exact subset split certificate check intended for |C| <= 18.")
        limit = (1 << (m - 1)) - 1
        for sub in range(limit):
            full_mask = 1 | (sub << 1)
            s_nodes = [blk[i] for i in range(m) if (full_mask >> i) & 1]
            t_nodes = [blk[i] for i in range(m) if not ((full_mask >> i) & 1)]
            cut_wt: ExactNumber = Fraction(0)
            for u in s_nodes:
                for v in t_nodes:
                    cut_wt = cut_wt + we[u][v] + we[v][u]
            thresh = 2 * Fraction(gamma_ex) * len(s_nodes) * len(t_nodes)
            if cut_wt < thresh - Fraction(tol_ex):
                is_cohesive = False
                break
        if not is_cohesive:
            break

    # 2. External pair loose-coupling check
    is_loosely_coupled = True
    k = len(partition)
    for i in range(k):
        for j in range(i + 1, k):
            ci, cj = partition[i], partition[j]
            cross_wt: ExactNumber = Fraction(0)
            for u in ci:
                for v in cj:
                    cross_wt = cross_wt + we[u][v] + we[v][u]
            thresh = 2 * Fraction(gamma_ex) * len(ci) * len(cj)
            if cross_wt > thresh + Fraction(tol_ex):
                is_loosely_coupled = False
                break
        if not is_loosely_coupled:
            break

    return is_cohesive, is_loosely_coupled


def _solve_pairwise_cluster_bnb_exact(
    n: int,
    pair_affinity: List[List[ExactNumber]],
    const_offset: ExactNumber,
    zero: ExactNumber,
) -> Tuple[ExactNumber, SetPartition, Tuple[int, ...], int]:
    """
    Certified exact Branch-and-Bound maximizer in `int` or `Fraction` arithmetic (`eps = 0`):
        max_{P in Pi(V)} [ const_offset + sum_{C in P} sum_{{u, v} subset C, u < v} pair_affinity[u][v] ]

    Tie-breaking rule:
        Strictly prefers larger exact objective value; on exact mathematical equality,
        selects the partition with the lexicographically smallest Restricted Growth String (RGS).
    """
    if n == 1:
        return const_offset, ((0,),), (0,), 1

    # Order vertices by decreasing exact positive affinity potential (no float() overflow!)
    pos_pot: List[ExactNumber] = [
        sum((pair_affinity[u][v] for v in range(n) if v != u and pair_affinity[u][v] > 0), zero)
        for u in range(n)
    ]
    order = sorted(range(n), key=lambda u: (-pos_pot[u], u))

    # Re-indexed affinity matrix S[i][j] = pair_affinity[order[i]][order[j]]
    S: List[List[ExactNumber]] = [
        [pair_affinity[order[i]][order[j]] for j in range(n)] for i in range(n)
    ]

    # Precompute exact suffix sum of positive pairs among unassigned indices >= t
    rem_pos_pairs: List[ExactNumber] = [zero] * (n + 1)
    running: ExactNumber = zero
    for i in range(n - 1, -1, -1):
        for j in range(i + 1, n):
            if S[i][j] > 0:
                running = running + S[i][j]
        rem_pos_pairs[i] = running

    def _eval_part(p: SetPartition) -> ExactNumber:
        acc: ExactNumber = zero
        for blk in p:
            m = len(blk)
            for a in range(m):
                ua = blk[a]
                row = pair_affinity[ua]
                for b in range(a + 1, m):
                    acc = acc + row[blk[b]]
        return acc

    coarse_part: SetPartition = (tuple(range(n)),)
    sing_part: SetPartition = tuple((v,) for v in range(n))
    best_pair_sum: ExactNumber = _eval_part(coarse_part)
    best_part: SetPartition = coarse_part
    best_rgs: Tuple[int, ...] = partition_to_rgs(coarse_part, n)

    def _consider_candidate(cand_part: SetPartition, cand_sum: ExactNumber) -> None:
        nonlocal best_pair_sum, best_part, best_rgs
        cand_rgs = partition_to_rgs(cand_part, n)
        if cand_sum > best_pair_sum or (cand_sum == best_pair_sum and cand_rgs < best_rgs):
            best_pair_sum = cand_sum
            best_part = cand_part
            best_rgs = cand_rgs

    _consider_candidate(sing_part, zero)

    # Exact greedy + local move warm-start
    labels = list(range(n))
    improved = True
    while improved:
        improved = False
        for u in order:
            curr_c = labels[u]
            used_clusters = sorted(set(labels))
            fresh_c = used_clusters[-1] + 1
            best_delta: ExactNumber = zero
            best_target = curr_c
            curr_aff: ExactNumber = sum(
                (pair_affinity[u][v] for v in range(n) if v != u and labels[v] == curr_c),
                zero,
            )
            for target_c in used_clusters + [fresh_c]:
                if target_c == curr_c:
                    continue
                new_aff: ExactNumber = sum(
                    (pair_affinity[u][v] for v in range(n) if v != u and labels[v] == target_c),
                    zero,
                )
                delta = new_aff - curr_aff
                if delta > best_delta:
                    best_delta = delta
                    best_target = target_c
            if best_target != curr_c:
                labels[u] = best_target
                improved = True

    warm_part = rgs_to_partition(labels)
    _consider_candidate(warm_part, _eval_part(warm_part))

    cluster_sum: List[List[ExactNumber]] = [[S[0][x] for x in range(n)]]
    clusters_orig: List[List[int]] = [[order[0]]]
    search_nodes = 0

    # Purely iterative explicit-stack Branch-and-Bound (zero recursion at arbitrary n)
    bnb_stack: List[List[object]] = []

    def _enter_pairwise_node(depth: int, curr_sum: ExactNumber, num_clusters: int) -> None:
        nonlocal search_nodes
        search_nodes += 1

        if depth == n:
            cand_part = canonicalize_partition(clusters_orig[:num_clusters], n)
            _consider_candidate(cand_part, curr_sum)
            return

        # Certified exact admissible upper bound
        cross_ub: ExactNumber = zero
        for x in range(depth, n):
            best_x: ExactNumber = zero
            for q in range(num_clusters):
                val = cluster_sum[q][x]
                if val > best_x:
                    best_x = val
            cross_ub = cross_ub + best_x

        ub = curr_sum + cross_ub + rem_pos_pairs[depth]
        # Strict `<` in exact arithmetic: preserves exact ties for canonical RGS selection
        # and NEVER prunes a strictly better completion!
        if ub < best_pair_sum:
            return

        choices: List[Tuple[ExactNumber, int]] = [
            (cluster_sum[q][depth], q) for q in range(num_clusters)
        ]
        choices.append((zero, num_clusters))
        choices.sort(key=lambda item: (-item[0], item[1]))
        bnb_stack.append([depth, curr_sum, num_clusters, choices, 0, -1])

    _enter_pairwise_node(1, zero, 1)

    while bnb_stack:
        frame = bnb_stack[-1]
        depth = frame[0]  # type: ignore[assignment]
        curr_sum = frame[1]  # type: ignore[assignment]
        num_clusters = frame[2]  # type: ignore[assignment]
        choices = frame[3]  # type: ignore[assignment]
        choice_idx = frame[4]  # type: ignore[assignment]
        active_q = frame[5]  # type: ignore[assignment]
        row_s = S[depth]

        if active_q != -1:
            if active_q < num_clusters:
                cs_q = cluster_sum[active_q]
                for x in range(depth + 1, n):
                    cs_q[x] = cs_q[x] - row_s[x]
                clusters_orig[active_q].pop()
            frame[5] = -1

        if choice_idx >= len(choices):
            bnb_stack.pop()
            continue

        gain, q = choices[choice_idx]
        frame[4] = choice_idx + 1
        frame[5] = q
        u_orig = order[depth]

        if q < num_clusters:
            clusters_orig[q].append(u_orig)
            cs_q = cluster_sum[q]
            for x in range(depth + 1, n):
                cs_q[x] = cs_q[x] + row_s[x]
            _enter_pairwise_node(depth + 1, curr_sum + gain, num_clusters)
        else:
            if len(clusters_orig) == num_clusters:
                clusters_orig.append([u_orig])
                cluster_sum.append([zero] * n)
            else:
                clusters_orig[num_clusters] = [u_orig]
            cs_new = cluster_sum[num_clusters]
            for x in range(depth + 1, n):
                cs_new[x] = row_s[x]
            _enter_pairwise_node(depth + 1, curr_sum, num_clusters + 1)

    exact_opt = const_offset + best_pair_sum
    return exact_opt, best_part, best_rgs, search_nodes


def solve_directed_cpm(
    digraph: GeneralDigraph,
    gamma: Number,
    include_self_loops: bool = False,
) -> SetPartitionResult:
    """
    Certified exact Directed Correlation Clustering / Constant Potts Model (CPM) solver
    for arbitrary general cyclic digraphs (executes internally in exact int/Fraction arithmetic).
    """
    gamma_ex = _validate_and_to_exact(gamma, "gamma", allow_negative=True)
    n = digraph.n
    use_int = digraph.is_exact_int and isinstance(gamma_ex, int)
    as_frac = digraph.has_fraction_input and isinstance(gamma, (int, Fraction))
    zero: ExactNumber = 0 if use_int else Fraction(0)
    if not use_int:
        gamma_ex = Fraction(gamma_ex)
    loop_const: ExactNumber = (
        (int(digraph.w_loop_exact) if use_int else Fraction(digraph.w_loop_exact))
        if include_self_loops
        else zero
    )

    if n == 1:
        part: SetPartition = ((0,),)
        return SetPartitionResult(
            optimal_value=_format_number(loop_const, use_int, as_frac),
            partition=part,
            num_clusters=1,
            rgs=(0,),
            search_nodes=1,
            exact_value=loop_const,
        )

    # Fast path 1: gamma <= 0 => {V} achieves global maximum W_off - gamma * n * (n - 1)
    if gamma_ex <= 0:
        part = (tuple(range(n)),)
        w_off_val: ExactNumber = (
            int(digraph.w_off_exact) if use_int else Fraction(digraph.w_off_exact)
        )
        exact_val: ExactNumber = loop_const + w_off_val - gamma_ex * n * (n - 1)
        return SetPartitionResult(
            optimal_value=_format_number(exact_val, use_int, as_frac),
            partition=part,
            num_clusters=1,
            rgs=(0,) * n,
            search_nodes=1,
            exact_value=exact_val,
        )

    # Fast path 2: gamma > gamma_max(D) => singletons uniquely optimal
    we = digraph.w_exact
    max_pair_sum: ExactNumber = zero
    for u in range(n):
        for v in range(u + 1, n):
            s = (int(we[u][v]) + int(we[v][u])) if use_int else (Fraction(we[u][v]) + Fraction(we[v][u]))
            if s > max_pair_sum:
                max_pair_sum = s
    if 2 * gamma_ex > max_pair_sum:
        part = tuple((v,) for v in range(n))
        return SetPartitionResult(
            optimal_value=_format_number(loop_const, use_int, as_frac),
            partition=part,
            num_clusters=n,
            rgs=tuple(range(n)),
            search_nodes=1,
            exact_value=loop_const,
        )

    # Exact WCC additive decomposition for gamma > 0
    wccs = weak_connected_components(digraph)
    all_blocks: List[Tuple[int, ...]] = []
    total_off_val: ExactNumber = zero
    total_nodes = 0

    for comp in wccs:
        m = len(comp)
        if m == 1:
            all_blocks.append(comp)
            total_nodes += 1
            continue
        pair_aff: List[List[ExactNumber]] = [[zero] * m for _ in range(m)]
        for i in range(m):
            ui = comp[i]
            for j in range(i + 1, m):
                uj = comp[j]
                if use_int:
                    val: ExactNumber = int(we[ui][uj]) + int(we[uj][ui]) - 2 * int(gamma_ex)
                else:
                    val = Fraction(we[ui][uj]) + Fraction(we[uj][ui]) - 2 * Fraction(gamma_ex)
                pair_aff[i][j] = val
                pair_aff[j][i] = val
        sub_val, sub_part, _, sub_nodes = _solve_pairwise_cluster_bnb_exact(
            n=m,
            pair_affinity=pair_aff,
            const_offset=zero,
            zero=zero,
        )
        total_off_val = total_off_val + sub_val
        total_nodes += sub_nodes
        for sub_blk in sub_part:
            all_blocks.append(tuple(comp[idx] for idx in sub_blk))

    final_part = canonicalize_partition(all_blocks, n)
    exact_total = loop_const + total_off_val
    return SetPartitionResult(
        optimal_value=_format_number(exact_total, use_int, as_frac),
        partition=final_part,
        num_clusters=len(final_part),
        rgs=partition_to_rgs(final_part, n),
        search_nodes=total_nodes,
        exact_value=exact_total,
    )


def solve_directed_cpm_bruteforce(
    digraph: GeneralDigraph,
    gamma: Number,
    include_self_loops: bool = False,
) -> SetPartitionResult:
    """Exhaustive Bell-number B_n solver for Directed CPM in exact int/Fraction arithmetic."""
    gamma_ex = _validate_and_to_exact(gamma, "gamma", allow_negative=True)
    n = digraph.n
    use_int = digraph.is_exact_int and isinstance(gamma_ex, int)
    as_frac = digraph.has_fraction_input and isinstance(gamma, (int, Fraction))
    if not use_int:
        gamma_ex = Fraction(gamma_ex)

    best_val: Optional[ExactNumber] = None
    best_part: Optional[SetPartition] = None
    count = 0

    for part in enumerate_set_partitions(n):
        count += 1
        val = _cpm_objective_exact(
            digraph, part, gamma_ex, include_self_loops=include_self_loops, use_int=use_int
        )
        if best_val is None or val > best_val:
            best_val = val
            best_part = part

    assert best_part is not None and best_val is not None
    return SetPartitionResult(
        optimal_value=_format_number(best_val, use_int, as_frac),
        partition=best_part,
        num_clusters=len(best_part),
        rgs=partition_to_rgs(best_part, n),
        search_nodes=count,
        exact_value=best_val,
    )


def _directed_modularity_exact(
    digraph: GeneralDigraph, partition: SetPartition
) -> Fraction:
    m = Fraction(digraph.w_tot_exact)
    if m <= 0:
        return Fraction(0)
    we = digraph.w_exact
    d_out = digraph.out_strength_exact
    d_in = digraph.in_strength_exact
    acc = Fraction(0)
    for blk in partition:
        for u in blk:
            du = Fraction(d_out[u])
            row = we[u]
            for v in blk:
                acc += Fraction(row[v]) - (du * Fraction(d_in[v])) / m
    return acc / m


def directed_modularity_objective(
    digraph: GeneralDigraph,
    partition: SetPartition,
    as_fraction: bool = False,
) -> Number:
    """
    Evaluate Leicht-Newman Directed Modularity (2008) in exact rational arithmetic:
      Q_dir(P) = (1 / m) * sum_{C in P} sum_{u, v in C} [ w(u, v) - d_u^+ * d_v^- / m ],
    where m = W_tot(D) > 0. Returns 0.0 (or Fraction(0)) when m == 0.
    """
    canonicalize_partition(partition, digraph.n)
    q_ex = _directed_modularity_exact(digraph, partition)
    return q_ex if as_fraction else _safe_float_or_exact(q_ex)


def solve_directed_modularity(digraph: GeneralDigraph) -> SetPartitionResult:
    """
    Certified exact Leicht-Newman Directed Modularity maximizer over Pi(V) via
    exact-Fraction pairwise modularity-matrix Branch-and-Bound.
    """
    n = digraph.n
    m = Fraction(digraph.w_tot_exact)
    if m <= 0:
        part = (tuple(range(n)),)
        return SetPartitionResult(
            optimal_value=0.0,
            partition=part,
            num_clusters=1,
            rgs=(0,) * n,
            search_nodes=1,
            exact_value=Fraction(0),
        )

    we = digraph.w_exact
    d_out = digraph.out_strength_exact
    d_in = digraph.in_strength_exact
    diag_const = sum(
        ((Fraction(we[v][v]) - Fraction(d_out[v]) * Fraction(d_in[v]) / m) / m for v in range(n)),
        Fraction(0),
    )
    pair_aff: List[List[ExactNumber]] = [[Fraction(0)] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            b_sym = (
                Fraction(we[u][v])
                + Fraction(we[v][u])
                - (Fraction(d_out[u]) * Fraction(d_in[v]) + Fraction(d_out[v]) * Fraction(d_in[u])) / m
            ) / m
            pair_aff[u][v] = b_sym
            pair_aff[v][u] = b_sym

    exact_opt, best_part, best_rgs, nodes = _solve_pairwise_cluster_bnb_exact(
        n=n,
        pair_affinity=pair_aff,
        const_offset=diag_const,
        zero=Fraction(0),
    )
    return SetPartitionResult(
        optimal_value=_safe_float_or_exact(exact_opt),
        partition=best_part,
        num_clusters=len(best_part),
        rgs=best_rgs,
        search_nodes=nodes,
        exact_value=exact_opt,
    )


def solve_directed_modularity_bruteforce(digraph: GeneralDigraph) -> SetPartitionResult:
    """Exhaustive Bell-number B_n solver for Leicht-Newman Directed Modularity in exact Fraction arithmetic."""
    n = digraph.n
    best_val: Optional[Fraction] = None
    best_part: Optional[SetPartition] = None
    count = 0
    for part in enumerate_set_partitions(n):
        count += 1
        val = _directed_modularity_exact(digraph, part)
        if best_val is None or val > best_val:
            best_val = val
            best_part = part
    assert best_part is not None and best_val is not None
    return SetPartitionResult(
        optimal_value=_safe_float_or_exact(best_val),
        partition=best_part,
        num_clusters=len(best_part),
        rgs=partition_to_rgs(best_part, n),
        search_nodes=count,
        exact_value=best_val,
    )


def bunch_mq_1998_objective(
    digraph: GeneralDigraph,
    partition: SetPartition,
    as_fraction: bool = False,
) -> Number:
    """
    Evaluate Mancoridis et al. (IWPC 1998) Basic Modularization Quality (MQ) in exact Fractions:
      A_i = W(C_i, C_i) / |C_i|^2,
      E_{ij} = (W(C_i, C_j) + W(C_j, C_i)) / (2 |C_i| |C_j|),
      MQ(P) = A_1 if k == 1 else (1/k) sum_i A_i - (1 / C(k, 2)) sum_{i < j} E_{ij}.
    """
    canonicalize_partition(partition, digraph.n)
    k = len(partition)
    we = digraph.w_exact
    a_sum = Fraction(0)
    for blk in partition:
        mu = sum((Fraction(we[u][v]) for u in blk for v in blk), Fraction(0))
        a_sum += mu / Fraction(len(blk) ** 2)
    if k == 1:
        return a_sum if as_fraction else _safe_float_or_exact(a_sum)
    e_sum = Fraction(0)
    for i in range(k):
        ci = partition[i]
        for j in range(i + 1, k):
            cj = partition[j]
            eps_ij = sum(
                (Fraction(we[u][v]) + Fraction(we[v][u]) for u in ci for v in cj),
                Fraction(0),
            )
            e_sum += eps_ij / Fraction(2 * len(ci) * len(cj))
    mq = (a_sum / Fraction(k)) - (Fraction(2) * e_sum / Fraction(k * (k - 1)))
    return mq if as_fraction else _safe_float_or_exact(mq)


def turbo_mq_objective(
    digraph: GeneralDigraph,
    partition: SetPartition,
    as_fraction: bool = False,
) -> Number:
    """
    Evaluate Mitchell & Mancoridis (ICSM 1999 / IEEE TSE 2006) Turbo-MQ in exact Fractions:
      MQ_Turbo(P) = sum_{C in P, W(C,C) > 0} [ 2 W(C,C) / (2 W(C,C) + W(C, V\\C) + W(V\\C, C)) ].
    """
    canonicalize_partition(partition, digraph.n)
    we = digraph.w_exact
    n = digraph.n
    total = Fraction(0)
    for blk in partition:
        blk_set = set(blk)
        outside = [v for v in range(n) if v not in blk_set]
        mu = sum((Fraction(we[u][v]) for u in blk for v in blk), Fraction(0))
        if mu <= 0:
            continue
        cut = sum(
            (Fraction(we[u][v]) + Fraction(we[v][u]) for u in blk for v in outside),
            Fraction(0),
        )
        total += (Fraction(2) * mu) / (Fraction(2) * mu + cut)
    return total if as_fraction else _safe_float_or_exact(total)


# ============================================================================
# 5. Capacity-Constrained k-Way Cut & Out-Star Hypergraph Multicast Partitioning
# ============================================================================

VALID_CUT_MODES = ("multicast_conn", "multicast_exit", "edge_cut")


@dataclass(frozen=True)
class CapacitatedPartitionResult:
    feasible: bool
    optimal_cost: Optional[Number]
    mapping: Optional[Tuple[int, ...]]
    block_counts: Optional[Tuple[int, ...]]
    method: str = ""
    work_ops: int = 0
    exact_cost: Optional[ExactNumber] = None


def _evaluate_capacitated_cost_exact(
    digraph: GeneralDigraph,
    mapping: Sequence[int],
    k: int,
    mode: str,
) -> ExactNumber:
    if mode not in VALID_CUT_MODES:
        raise ValueError(f"Unknown mode {mode!r}; expected one of {VALID_CUT_MODES}.")
    n = digraph.n
    if len(mapping) != n:
        raise ValueError(f"mapping length {len(mapping)} != n ({n}).")
    for v, pv in enumerate(mapping):
        if not isinstance(pv, int) or isinstance(pv, bool) or not (0 <= pv < k):
            raise ValueError(f"Invalid core assignment P({v}) = {pv!r} for k = {k}.")

    total: ExactNumber = 0 if digraph.is_exact_int else Fraction(0)
    if mode == "edge_cut":
        we = digraph.w_exact
        for u in range(n):
            pu = mapping[u]
            row = we[u]
            for v in digraph.out_neighbors_strict[u]:
                if mapping[v] != pu:
                    total = total + row[v]
    elif mode == "multicast_exit":
        for v in range(n):
            pv = mapping[v]
            if any(mapping[u] != pv for u in digraph.out_neighbors_strict[v]):
                total = total + digraph.r_exact[v]
    else:  # multicast_conn
        for v in range(n):
            out_nb = digraph.out_neighbors_strict[v]
            if not out_nb:
                continue
            cores = {mapping[v]}
            for u in out_nb:
                cores.add(mapping[u])
            if len(cores) > 1:
                total = total + digraph.r_exact[v] * (len(cores) - 1)
    return total


def evaluate_capacitated_cost(
    digraph: GeneralDigraph,
    mapping: Sequence[int],
    k: int,
    mode: str = "multicast_conn",
    as_exact: bool = False,
) -> Number:
    """
    Evaluate k-way partition cost in exact arithmetic for `mapping` : V -> {0, ..., k-1}:
      - `multicast_conn`: sum_v r_v * (|{P(u) : u in {v} U N^+(v)}| - 1)
      - `multicast_exit`: sum_v r_v * 1{exists u in N^+(v) : P(u) != P(v)}
      - `edge_cut`:       sum_{u != v, P(u) != P(v)} w(u, v)
    """
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise ValueError(f"k must be a positive integer, got {k!r}.")
    exact_c = _evaluate_capacitated_cost_exact(digraph, mapping, k=k, mode=mode)
    if as_exact:
        return exact_c
    return _format_number(exact_c, digraph.is_exact_int, digraph.has_fraction_input)


# ----------------------------------------------------------------------------
# 5A. Polynomial-Time Island: Lawler Auxiliary Flow Network for Unconstrained
#     2-Terminal Out-Star Hypergraph Multicast Min-Cut on Arbitrary Cyclic Digraphs
# ----------------------------------------------------------------------------


def solve_unconstrained_terminal_multicast_mincut(
    digraph: GeneralDigraph,
    terminals_0: Sequence[int],
    terminals_1: Sequence[int],
) -> CapacitatedPartitionResult:
    """
    Exact polynomial-time solver for unconstrained 2-way Out-Star Hypergraph
    Multicast Min-Cut separating non-empty disjoint terminal sets S_0, S_1 subset V:
        min_{P : V -> {0, 1}, P(S_0) = 0, P(S_1) = 1} C_mcast(P)
    via Lawler's directed hypergraph flow network + Dinic's max-flow algorithm
    in exact `int`/`Fraction` arithmetic (no positive residual bottleneck is ever dropped).
    """
    n = digraph.n
    s0 = set(terminals_0)
    s1 = set(terminals_1)
    if not s0 or not s1:
        raise ValueError("terminals_0 and terminals_1 must both be non-empty.")
    for u in s0 | s1:
        if not isinstance(u, int) or isinstance(u, bool) or not (0 <= u < n):
            raise ValueError(f"Terminal vertex {u!r} out of range [0, {n - 1}].")
    if s0 & s1:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="lawler_maxflow",
            work_ops=0,
            exact_cost=None,
        )

    use_int = digraph.is_exact_int
    zero: ExactNumber = 0 if use_int else Fraction(0)
    one: ExactNumber = 1 if use_int else Fraction(1)
    # Any cut separating S_0 from S_1 without cutting infinite arcs has capacity <= sum(r_exact) < inf_cap
    inf_cap: ExactNumber = sum(digraph.r_exact, zero) + one

    src = n
    snk = n + 1
    next_id = n + 2
    active_stars: List[Tuple[int, int, int]] = []
    for v in range(n):
        if digraph.r_exact[v] > 0 and digraph.out_neighbors_strict[v]:
            active_stars.append((v, next_id, next_id + 1))
            next_id += 2

    total_nodes = next_id
    adj: List[List[List[Union[int, ExactNumber]]]] = [[] for _ in range(total_nodes)]

    def _add_arc(u: int, v: int, cap: ExactNumber) -> None:
        fwd_idx = len(adj[u])
        rev_idx = len(adj[v])
        adj[u].append([v, cap, rev_idx])
        adj[v].append([u, zero, fwd_idx])

    for u in s0:
        _add_arc(src, u, inf_cap)
    for u in s1:
        _add_arc(u, snk, inf_cap)

    for v, v_in, v_out in active_stars:
        _add_arc(v_in, v_out, digraph.r_exact[v])
        ev = (v,) + digraph.out_neighbors_strict[v]
        for u in ev:
            _add_arc(u, v_in, inf_cap)
            _add_arc(v_out, u, inf_cap)

    # Dinic's max-flow in exact int/Fraction arithmetic (`rem > 0` is exact!)
    flow: ExactNumber = zero
    level = [-1] * total_nodes
    work_ops = 0

    def _bfs() -> bool:
        for i in range(total_nodes):
            level[i] = -1
        level[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            for edge in adj[u]:
                nxt = int(edge[0])
                rem = edge[1]
                if level[nxt] < 0 and rem > 0:
                    level[nxt] = level[u] + 1
                    q.append(nxt)
        return level[snk] >= 0

    # Purely iterative Dinic blocking-flow augmenting paths (stack-safe for arbitrary network depth 3n+)
    while _bfs():
        ptr = [0] * total_nodes
        while True:
            path_nodes: List[int] = [src]
            path_edges: List[List[Union[int, ExactNumber]]] = []
            while path_nodes and path_nodes[-1] != snk:
                u = path_nodes[-1]
                work_ops += 1
                adj_u = adj[u]
                deg_u = len(adj_u)
                while ptr[u] < deg_u:
                    edge = adj_u[ptr[u]]
                    nxt = int(edge[0])
                    if level[nxt] == level[u] + 1 and edge[1] > 0:
                        path_nodes.append(nxt)
                        path_edges.append(edge)
                        break
                    ptr[u] += 1
                else:
                    # Dead end in current level graph: prune u and advance parent's pointer
                    level[u] = -1
                    path_nodes.pop()
                    if path_edges:
                        path_edges.pop()
                        ptr[path_nodes[-1]] += 1
            if not path_nodes:
                break
            work_ops += 1
            tr: ExactNumber = path_edges[0][1]  # type: ignore[assignment]
            for edge in path_edges[1:]:
                rem_e = edge[1]
                if rem_e < tr:  # type: ignore[operator]
                    tr = rem_e  # type: ignore[assignment]
            for u_idx, edge in enumerate(path_edges):
                nxt = int(edge[0])
                rev_idx = int(edge[2])
                edge[1] = edge[1] - tr  # type: ignore[operator]
                adj[nxt][rev_idx][1] = adj[nxt][rev_idx][1] + tr  # type: ignore[operator]
                if edge[1] == 0:
                    ptr[path_nodes[u_idx]] += 1
            flow = flow + tr

    # Extract reachable s-side of minimum s-t cut using exact `rem > 0`
    visited = [False] * total_nodes
    visited[src] = True
    q = deque([src])
    while q:
        u = q.popleft()
        for edge in adj[u]:
            nxt = int(edge[0])
            rem = edge[1]
            if not visited[nxt] and rem > 0:
                visited[nxt] = True
                q.append(nxt)

    mapping = tuple(0 if visited[v] else 1 for v in range(n))
    c0 = sum(1 for c in mapping if c == 0)
    exact_cost = _evaluate_capacitated_cost_exact(digraph, mapping, k=2, mode="multicast_conn")
    return CapacitatedPartitionResult(
        feasible=True,
        optimal_cost=_format_number(exact_cost, digraph.is_exact_int, digraph.has_fraction_input),
        mapping=mapping,
        block_counts=(c0, n - c0),
        method="lawler_maxflow",
        work_ops=work_ops,
        exact_cost=exact_cost,
    )


# ----------------------------------------------------------------------------
# 5B. Iterative Bounded-Treewidth XP Nice-Tree-Decomposition Dynamic Programming
# ----------------------------------------------------------------------------


@dataclass
class _NiceTDNode:
    kind: str  # "LEAF", "INTRO", "FORGET", "JOIN"
    bag: Tuple[int, ...]
    vertex: int = -1
    left: int = -1
    right: int = -1


def _build_min_fill_nice_td(
    num_nodes: int, edges: Iterable[Tuple[int, int]], max_tw: int
) -> Optional[Tuple[int, List[_NiceTDNode], int]]:
    """
    Construct a rooted Nice Tree Decomposition of an undirected graph on {0, ..., num_nodes-1}
    via Greedy Min-Fill elimination if the heuristic width <= max_tw.
    Completely iterative (stack-based) so deep chains/trees (n >= 1100+) never hit RecursionError,
    with an O(1) degree-<=1 fast queue so trees/paths eliminate in linear time.
    """
    adj: List[Set[int]] = [set() for _ in range(num_nodes)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)

    if num_nodes == 0:
        return 0, [_NiceTDNode("LEAF", ())], 0

    cur_adj = [set(s) for s in adj]
    active = set(range(num_nodes))
    # Any vertex of degree <= 1 has 0 neighbor pairs => guaranteed optimal fill-in == 0!
    low_deg_queue: deque[int] = deque(sorted(v for v in range(num_nodes) if len(cur_adj[v]) <= 1))

    elim_order: List[int] = []
    elim_pos = [-1] * num_nodes
    elim_neighbors: List[Tuple[int, ...]] = []
    width = 0

    for step in range(num_nodes):
        best_v = -1
        # Fast O(1) pop if a degree-0 or degree-1 vertex is available
        while low_deg_queue:
            cand = low_deg_queue[0]
            if cand not in active or len(cur_adj[cand]) > 1:
                low_deg_queue.popleft()
                continue
            # Prefer degree 0 over degree 1 if needed, or pop first valid low-deg vertex
            best_v = low_deg_queue.popleft()
            break

        if best_v == -1:
            best_fill = 10**18
            best_deg = 10**18
            for v in active:
                nb = list(cur_adj[v])
                deg = len(nb)
                fill = 0
                for i in range(deg):
                    ni = nb[i]
                    ni_adj = cur_adj[ni]
                    for j in range(i + 1, deg):
                        if nb[j] not in ni_adj:
                            fill += 1
                            if fill > best_fill:
                                break
                    if fill > best_fill:
                        break
                if (fill, deg, v) < (best_fill, best_deg, best_v if best_v >= 0 else 10**18):
                    best_fill = fill
                    best_deg = deg
                    best_v = v

        best_deg_actual = len(cur_adj[best_v])
        if best_deg_actual > max_tw:
            return None
        if best_deg_actual > width:
            width = best_deg_actual

        nb_tuple = tuple(sorted(cur_adj[best_v]))
        elim_order.append(best_v)
        elim_pos[best_v] = step
        elim_neighbors.append(nb_tuple)

        active.remove(best_v)
        for u in nb_tuple:
            cur_adj[u].discard(best_v)
        for i in range(len(nb_tuple)):
            ui = nb_tuple[i]
            for j in range(i + 1, len(nb_tuple)):
                uj = nb_tuple[j]
                cur_adj[ui].add(uj)
                cur_adj[uj].add(ui)
        for u in nb_tuple:
            if len(cur_adj[u]) <= 1:
                low_deg_queue.append(u)

    raw_bags: List[Tuple[int, ...]] = []
    children: List[List[int]] = [[] for _ in range(num_nodes)]
    roots: List[int] = []

    for i in range(num_nodes):
        v = elim_order[i]
        nb = elim_neighbors[i]
        raw_bags.append(tuple(sorted((v,) + nb)))
        if nb:
            parent_v = min(nb, key=lambda u: elim_pos[u])
            parent_idx = elim_pos[parent_v]
            children[parent_idx].append(i)
        else:
            roots.append(i)

    nice_nodes: List[_NiceTDNode] = []

    def _transition_bag(
        child_nice_idx: int, from_bag: Tuple[int, ...], to_bag: Tuple[int, ...]
    ) -> int:
        from_set = set(from_bag)
        to_set = set(to_bag)
        curr_set = set(from_bag)
        curr_idx = child_nice_idx
        for x in sorted(from_set - to_set):
            curr_set.remove(x)
            nice_nodes.append(
                _NiceTDNode("FORGET", tuple(sorted(curr_set)), vertex=x, left=curr_idx)
            )
            curr_idx = len(nice_nodes) - 1
        for x in sorted(to_set - from_set):
            curr_set.add(x)
            nice_nodes.append(
                _NiceTDNode("INTRO", tuple(sorted(curr_set)), vertex=x, left=curr_idx)
            )
            curr_idx = len(nice_nodes) - 1
        return curr_idx

    # Iterative post-order traversal over raw decomposition forest
    postorder: List[int] = []
    stack_po: List[Tuple[int, bool]] = [(r, False) for r in reversed(roots)]
    while stack_po:
        u, expanded = stack_po.pop()
        if expanded:
            postorder.append(u)
        else:
            stack_po.append((u, True))
            for c_raw in reversed(children[u]):
                stack_po.append((c_raw, False))

    compiled_nice_idx = [-1] * num_nodes
    for raw_idx in postorder:
        target_bag = raw_bags[raw_idx]
        ch = children[raw_idx]
        if not ch:
            nice_nodes.append(_NiceTDNode("LEAF", ()))
            leaf_idx = len(nice_nodes) - 1
            compiled_nice_idx[raw_idx] = _transition_bag(leaf_idx, (), target_bag)
        else:
            curr_idx = _transition_bag(
                compiled_nice_idx[ch[0]], raw_bags[ch[0]], target_bag
            )
            for c_raw in ch[1:]:
                c_aligned = _transition_bag(
                    compiled_nice_idx[c_raw], raw_bags[c_raw], target_bag
                )
                nice_nodes.append(
                    _NiceTDNode("JOIN", target_bag, left=curr_idx, right=c_aligned)
                )
                curr_idx = len(nice_nodes) - 1
            compiled_nice_idx[raw_idx] = curr_idx

    compiled_roots: List[int] = [
        _transition_bag(compiled_nice_idx[r_raw], raw_bags[r_raw], ())
        for r_raw in roots
    ]
    final_root = compiled_roots[0]
    for nxt_r in compiled_roots[1:]:
        nice_nodes.append(_NiceTDNode("JOIN", (), left=final_root, right=nxt_r))
        final_root = len(nice_nodes) - 1

    return width, nice_nodes, final_root


def solve_capacitated_treewidth_dp(
    digraph: GeneralDigraph,
    capacities: Sequence[int],
    mode: str = "multicast_conn",
    max_tw: int = 4,
) -> Optional[CapacitatedPartitionResult]:
    """
    Exact Bounded-Treewidth XP Dynamic Programming solver on a rooted Nice Tree
    Decomposition (built iteratively via greedy min-fill) of:
      - The support graph G_sym(D) when mode == "edge_cut", or
      - The bipartite out-star incidence graph I(D) = (V U V_net, E_I) when
        mode in ("multicast_conn", "multicast_exit").

    Complexity on a width-w Nice TD:
      O(|T| * (w + k) * max(k, 4^k)^{w+1} * prod_{c=0}^{k-2} (min(n, B_c) + 1)^2)
      exact arithmetic operations (at k = 2: O(|T| * (w + 2) * 16^{w+1} * (min(n, B_0) + 1)^2),
      and O(|T| * (w + k) * k^{w+1} * prod_{c=0}^{k-2} (min(n, B_c) + 1)^2) for `edge_cut`).

    Notes:
      - Returns `None` if the greedy min-fill heuristic width exceeds `max_tw` or the
        table state-budget guard is exceeded (callers may fall back to Branch-and-Bound).
      - Guarantees exact global cost optimality, without promising the same canonical
        lexicographic tie-breaking order among equal-cost mappings as `solve_capacitated_partition_bnb`.
    """
    if mode not in VALID_CUT_MODES:
        raise ValueError(f"Unknown mode {mode!r}.")
    caps_validated = _validate_capacities(capacities)
    n = digraph.n
    k = len(caps_validated)
    if sum(caps_validated) < n:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="treewidth_dp",
            work_ops=0,
            exact_cost=None,
        )

    caps = tuple(min(n, b) for b in caps_validated)
    nonzero_cores = tuple(c for c in range(k) if caps[c] > 0)
    k_eff = max(1, len(nonzero_cores))

    cap_product = 1
    for b in caps[:-1]:
        cap_product *= b + 1
        if cap_product > 25000:
            return None
    if (k_eff ** (max_tw + 1)) * cap_product > 250000:
        max_tw = min(max_tw, 2)

    use_int = digraph.is_exact_int
    zero: ExactNumber = 0 if use_int else Fraction(0)

    active_star_sources: List[int] = []
    star_id_to_source: List[int] = []
    vertex_to_net_ids: List[Set[int]] = [set() for _ in range(n)]
    net_to_vertices: Dict[int, Set[int]] = {}

    td_edges: List[Tuple[int, int]] = []
    if mode == "edge_cut":
        num_td_nodes = n
        for u in range(n):
            for v in digraph.out_neighbors_strict[u]:
                if u < v or digraph.w_exact[v][u] == 0:
                    td_edges.append((u, v))
    else:
        for v in range(n):
            if digraph.r_exact[v] > 0 and digraph.out_neighbors_strict[v]:
                net_node = n + len(active_star_sources)
                active_star_sources.append(v)
                star_id_to_source.append(v)
                ev = (v,) + digraph.out_neighbors_strict[v]
                net_to_vertices[net_node] = set(ev)
                for u in ev:
                    vertex_to_net_ids[u].add(net_node)
                    td_edges.append((u, net_node))
        num_td_nodes = n + len(active_star_sources)

    td_built = _build_min_fill_nice_td(num_td_nodes, td_edges, max_tw=max_tw)
    if td_built is None:
        return None
    width, nice_nodes, root_idx = td_built

    has_net_nodes = (mode != "edge_cut") and bool(active_star_sources)
    if has_net_nodes and k_eff > 20:
        return None
    base_per_bag = max(k_eff, 1 << k_eff) if has_net_nodes else k_eff
    if (base_per_bag ** (width + 1)) * cap_product > 350000:
        return None

    StateKey = Tuple[Tuple[int, ...], Tuple[int, ...]]
    dp_tables: List[Dict[StateKey, ExactNumber]] = [{} for _ in range(len(nice_nodes))]
    back_tables: List[
        Dict[StateKey, Union[Tuple[StateKey], Tuple[StateKey, StateKey], Tuple[int, StateKey]]]
    ] = [{} for _ in range(len(nice_nodes))]
    work_ops = 0

    for t, node in enumerate(nice_nodes):
        bag = node.bag
        kind = node.kind
        table: Dict[StateKey, ExactNumber] = {}
        back: Dict[
            StateKey, Union[Tuple[StateKey], Tuple[StateKey, StateKey], Tuple[int, StateKey]]
        ] = {}

        if kind == "LEAF":
            init_key: StateKey = ((), (0,) * k)
            table[init_key] = zero
            back[init_key] = ()  # type: ignore[assignment]

        elif kind == "INTRO":
            child_tab = dp_tables[node.left]
            child_bag = nice_nodes[node.left].bag
            x = node.vertex
            pos = bag.index(x)

            if x < n:
                incident_net_positions = [
                    idx for idx, y in enumerate(child_bag) if y >= n and y in vertex_to_net_ids[x]
                ]
                for (c_vals, c_counts), c_cost in child_tab.items():
                    for core in nonzero_cores:
                        if c_counts[core] + 1 > caps[core]:
                            continue
                        work_ops += 1
                        new_counts_list = list(c_counts)
                        new_counts_list[core] += 1
                        new_counts = tuple(new_counts_list)

                        vals_mut = list(c_vals)
                        if incident_net_positions:
                            bit = 1 << core
                            for net_pos in incident_net_positions:
                                vals_mut[net_pos] |= bit
                        vals_mut.insert(pos, core)
                        new_key: StateKey = (tuple(vals_mut), new_counts)
                        prev = table.get(new_key)
                        if prev is None or c_cost < prev:
                            table[new_key] = c_cost
                            back[new_key] = ((c_vals, c_counts),)
            else:
                ev_set = net_to_vertices[x]
                member_positions = [
                    idx for idx, y in enumerate(child_bag) if y < n and y in ev_set
                ]
                for (c_vals, c_counts), c_cost in child_tab.items():
                    work_ops += 1
                    init_mask = 0
                    for mp in member_positions:
                        init_mask |= 1 << c_vals[mp]
                    vals_mut = list(c_vals)
                    vals_mut.insert(pos, init_mask)
                    new_key = (tuple(vals_mut), c_counts)
                    prev = table.get(new_key)
                    if prev is None or c_cost < prev:
                        table[new_key] = c_cost
                        back[new_key] = ((c_vals, c_counts),)

        elif kind == "FORGET":
            child_tab = dp_tables[node.left]
            child_bag = nice_nodes[node.left].bag
            x = node.vertex
            pos = child_bag.index(x)

            if x < n:
                rem_orig_positions: List[Tuple[int, ExactNumber]] = []
                if mode == "edge_cut":
                    for idx, y in enumerate(child_bag):
                        if idx != pos and y < n:
                            w_sym = digraph.w_exact[x][y] + digraph.w_exact[y][x]
                            if w_sym > 0:
                                rem_orig_positions.append((idx, w_sym))

                for (c_vals, c_counts), c_cost in child_tab.items():
                    work_ops += 1
                    core_x = c_vals[pos]
                    extra: ExactNumber = zero
                    for y_pos, w_sym in rem_orig_positions:
                        if c_vals[y_pos] != core_x:
                            extra = extra + w_sym
                    tot_cost = c_cost + extra
                    new_vals = c_vals[:pos] + c_vals[pos + 1 :]
                    new_key = (new_vals, c_counts)
                    prev = table.get(new_key)
                    if prev is None or tot_cost < prev:
                        table[new_key] = tot_cost
                        back[new_key] = (core_x, (c_vals, c_counts))
            else:
                src_v = star_id_to_source[x - n]
                rv = digraph.r_exact[src_v]
                for (c_vals, c_counts), c_cost in child_tab.items():
                    work_ops += 1
                    mask = c_vals[pos]
                    pc = mask.bit_count()
                    if mode == "multicast_conn":
                        extra = rv * (pc - 1) if pc >= 2 else zero
                    else:
                        extra = rv if pc >= 2 else zero
                    tot_cost = c_cost + extra
                    new_vals = c_vals[:pos] + c_vals[pos + 1 :]
                    new_key = (new_vals, c_counts)
                    prev = table.get(new_key)
                    if prev is None or tot_cost < prev:
                        table[new_key] = tot_cost
                        back[new_key] = ((c_vals, c_counts),)

        elif kind == "JOIN":
            left_tab = dp_tables[node.left]
            right_tab = dp_tables[node.right]
            orig_indices = [idx for idx, y in enumerate(bag) if y < n]
            net_indices = [idx for idx, y in enumerate(bag) if y >= n]

            left_groups: Dict[Tuple[int, ...], List[Tuple[StateKey, ExactNumber]]] = {}
            for l_key, l_cost in left_tab.items():
                l_vals = l_key[0]
                sig = tuple(l_vals[idx] for idx in orig_indices)
                left_groups.setdefault(sig, []).append((l_key, l_cost))

            right_groups: Dict[Tuple[int, ...], List[Tuple[StateKey, ExactNumber]]] = {}
            for r_key, r_cost in right_tab.items():
                r_vals = r_key[0]
                sig = tuple(r_vals[idx] for idx in orig_indices)
                right_groups.setdefault(sig, []).append((r_key, r_cost))

            for sig, l_list in left_groups.items():
                r_list = right_groups.get(sig)
                if not r_list:
                    continue
                bag_counts = [0] * k
                for c in sig:
                    bag_counts[c] += 1

                for l_key, l_cost in l_list:
                    l_vals, l_counts = l_key
                    for r_key, r_cost in r_list:
                        r_vals, r_counts = r_key
                        merged_counts_list = [0] * k
                        feasible_join = True
                        for c in range(k):
                            mc = l_counts[c] + r_counts[c] - bag_counts[c]
                            if mc > caps[c]:
                                feasible_join = False
                                break
                            merged_counts_list[c] = mc
                        if not feasible_join:
                            continue
                        work_ops += 1
                        merged_vals = list(l_vals)
                        for idx in net_indices:
                            merged_vals[idx] = l_vals[idx] | r_vals[idx]
                        new_key = (tuple(merged_vals), tuple(merged_counts_list))
                        tot_cost = l_cost + r_cost
                        prev = table.get(new_key)
                        if prev is None or tot_cost < prev:
                            table[new_key] = tot_cost
                            back[new_key] = (l_key, r_key)

        dp_tables[t] = table
        back_tables[t] = back
        # Free child DP tables once consumed to keep memory O(width) active frontier!
        if kind in ("INTRO", "FORGET"):
            dp_tables[node.left] = {}
        elif kind == "JOIN":
            dp_tables[node.left] = {}
            dp_tables[node.right] = {}

    root_tab = dp_tables[root_idx]
    best_cost: Optional[ExactNumber] = None
    best_root_key: Optional[StateKey] = None
    for key, cost in root_tab.items():
        _, counts = key
        if sum(counts) != n:
            continue
        if best_cost is None or cost < best_cost:
            best_cost = cost
            best_root_key = key

    if best_root_key is None or best_cost is None:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="treewidth_dp",
            work_ops=work_ops,
            exact_cost=None,
        )

    # Iterative (stack-based) backtracking to recover exact vertex assignments
    assignment = [-1] * n
    bt_stack: List[Tuple[int, StateKey]] = [(root_idx, best_root_key)]
    while bt_stack:
        t, key = bt_stack.pop()
        node = nice_nodes[t]
        kind = node.kind
        b_entry = back_tables[t][key]
        if kind == "LEAF":
            continue
        elif kind == "INTRO":
            bt_stack.append((node.left, b_entry[0]))  # type: ignore[arg-type]
        elif kind == "FORGET":
            if node.vertex < n:
                core_val, child_key = b_entry  # type: ignore[misc]
                assignment[node.vertex] = int(core_val)  # type: ignore[arg-type]
                bt_stack.append((node.left, child_key))  # type: ignore[arg-type]
            else:
                bt_stack.append((node.left, b_entry[0]))  # type: ignore[arg-type]
        elif kind == "JOIN":
            l_key, r_key = b_entry  # type: ignore[misc]
            bt_stack.append((node.right, r_key))  # type: ignore[arg-type]
            bt_stack.append((node.left, l_key))  # type: ignore[arg-type]

    mapping_tup = tuple(assignment)
    return CapacitatedPartitionResult(
        feasible=True,
        optimal_cost=_format_number(best_cost, digraph.is_exact_int, digraph.has_fraction_input),
        mapping=mapping_tup,
        block_counts=best_root_key[1],
        method=f"treewidth_dp(tw={width})",
        work_ops=work_ops,
        exact_cost=best_cost,
    )


# ----------------------------------------------------------------------------
# 5C. General Exact Branch-and-Bound for Arbitrary Dense / Cyclic Digraphs
# ----------------------------------------------------------------------------


def solve_capacitated_partition_bnb(
    digraph: GeneralDigraph,
    capacities: Sequence[int],
    mode: str = "multicast_conn",
) -> CapacitatedPartitionResult:
    """
    Certified exact k-way capacity-constrained Branch-and-Bound solver for arbitrary
    general cyclic digraphs across `multicast_conn`, `multicast_exit`, and `edge_cut`.

    Executes internally in exact `int`/`Fraction` arithmetic (`eps = 0`, `tie_tol = 0`):
      Strictly minimizes exact cost; on exact mathematical ties, prefers the
      lexicographically smallest assignment tuple (P(0), P(1), ..., P(n-1)).
    """
    if mode not in VALID_CUT_MODES:
        raise ValueError(f"Unknown mode {mode!r}.")
    caps_validated = _validate_capacities(capacities)
    n = digraph.n
    k = len(caps_validated)
    if sum(caps_validated) < n:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="branch_and_bound",
            work_ops=0,
            exact_cost=None,
        )

    use_int = digraph.is_exact_int
    zero: ExactNumber = 0 if use_int else Fraction(0)

    # Order vertices by decreasing exact incident weight / multicast importance (no float() overflow!)
    importance: List[ExactNumber] = []
    for v in range(n):
        if mode == "edge_cut":
            imp: ExactNumber = digraph.out_strength_exact[v] + digraph.in_strength_exact[v]
        else:
            imp = digraph.r_exact[v] * len(digraph.out_neighbors_strict[v]) + sum(
                (digraph.r_exact[u] for u in digraph.in_neighbors_strict[v]), zero
            )
        importance.append(imp)
    order = sorted(range(n), key=lambda v: (-importance[v], v))

    # Build initial feasible warm-start mapping + exact 1-move & 2-swap local search
    init_map = [0] * n
    rem = list(caps_validated)
    curr_c = 0
    for v in range(n):
        while rem[curr_c] == 0:
            curr_c += 1
        init_map[v] = curr_c
        rem[curr_c] -= 1

    best_map: Tuple[int, ...] = tuple(init_map)
    best_cost: ExactNumber = _evaluate_capacitated_cost_exact(digraph, best_map, k=k, mode=mode)

    work_map = list(best_map)
    work_counts = [sum(1 for x in work_map if x == c) for c in range(k)]
    max_warm_sweeps = 20 if n <= 100 else 3
    sweeps = 0
    improved = True
    while improved and sweeps < max_warm_sweeps:
        sweeps += 1
        improved = False
        for v in order:
            old_c = work_map[v]
            for new_c in range(k):
                if new_c == old_c or work_counts[new_c] >= caps_validated[new_c]:
                    continue
                work_map[v] = new_c
                cand_cost = _evaluate_capacitated_cost_exact(digraph, work_map, k=k, mode=mode)
                cand_tup = tuple(work_map)
                if cand_cost < best_cost or (cand_cost == best_cost and cand_tup < best_map):
                    best_cost = cand_cost
                    best_map = cand_tup
                    work_counts[old_c] -= 1
                    work_counts[new_c] += 1
                    old_c = new_c
                    improved = True
                else:
                    work_map[v] = old_c
        if n <= 30:
            for i in range(n):
                u = order[i]
                for j in range(i + 1, n):
                    v = order[j]
                    if work_map[u] == work_map[v]:
                        continue
                    work_map[u], work_map[v] = work_map[v], work_map[u]
                    cand_cost = _evaluate_capacitated_cost_exact(digraph, work_map, k=k, mode=mode)
                    cand_tup = tuple(work_map)
                    if cand_cost < best_cost or (cand_cost == best_cost and cand_tup < best_map):
                        best_cost = cand_cost
                        best_map = cand_tup
                        improved = True
                    else:
                        work_map[u], work_map[v] = work_map[v], work_map[u]

    assign = [-1] * n
    rem_caps = list(caps_validated)
    work_ops = 0

    def _try_prune_equal_lb() -> bool:
        """
        Certified tie-safe pruning when `lb == best_cost` (Greedy Prefix Exchange Lemma):
        Construct the pointwise-lexicographically smallest capacity-feasible completion `P_min`
        of `(assign, rem_caps)` by greedily assigning each unassigned vertex v = 0..n-1 to the
        smallest core c with remaining capacity > 0.
          - If `P_min >= best_map`, NO feasible completion in this subtree can beat `best_map`
            lexicographically (and none can achieve cost < `lb == best_cost`), so prune!
          - If `P_min < best_map` and `cost(P_min) == best_cost`, update `best_map = P_min`;
            now `P_min == best_map` extracts the unique best completion in this subtree, so prune!
        """
        nonlocal best_map
        temp_rem = list(rem_caps)
        first_avail = 0
        while first_avail < k and temp_rem[first_avail] == 0:
            first_avail += 1
        p_min_list = [0] * n
        decided_cmp = 0  # 0: equal so far, -1: p_min < best_map, +1: p_min > best_map
        for v_idx in range(n):
            av = assign[v_idx]
            if av == -1:
                if first_avail >= k:
                    return True
                av = first_avail
                temp_rem[av] -= 1
                while first_avail < k and temp_rem[first_avail] == 0:
                    first_avail += 1
            p_min_list[v_idx] = av
            if decided_cmp == 0:
                bm = best_map[v_idx]
                if av < bm:
                    decided_cmp = -1
                elif av > bm:
                    return True
        if decided_cmp >= 0:
            return True
        p_min_tup = tuple(p_min_list)
        if _evaluate_capacitated_cost_exact(digraph, p_min_tup, k=k, mode=mode) == best_cost:
            best_map = p_min_tup
            return True
        return False

    if mode == "edge_cut":
        sym_nb: List[List[Tuple[int, ExactNumber]]] = [[] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                ws = digraph.w_exact[u][v] + digraph.w_exact[v][u]
                if ws > 0:
                    sym_nb[u].append((v, ws))
                    sym_nb[v].append((u, ws))

        fixed_cut: List[List[ExactNumber]] = [[zero] * k for _ in range(n)]
        edge_stack: List[List[object]] = []

        def _enter_edge_node(
            depth: int, curr_cost: ExactNumber, rem_vertices: int, total_rem_cap: int
        ) -> None:
            nonlocal best_cost, best_map, work_ops
            work_ops += 1

            if depth == n:
                cand_tup = tuple(assign)
                if curr_cost < best_cost or (curr_cost == best_cost and cand_tup < best_map):
                    best_cost = curr_cost
                    best_map = cand_tup
                return

            if total_rem_cap < rem_vertices:
                return

            avail_cores = [c for c in range(k) if rem_caps[c] > 0]
            if not avail_cores:
                return
            lb_extra: ExactNumber = zero
            for pos in range(depth, n):
                x = order[pos]
                fc_x = fixed_cut[x]
                m_val = fc_x[avail_cores[0]]
                for c in avail_cores[1:]:
                    if fc_x[c] < m_val:
                        m_val = fc_x[c]
                lb_extra = lb_extra + m_val

            lb = curr_cost + lb_extra
            if lb > best_cost:
                return
            if lb == best_cost and _try_prune_equal_lb():
                return

            u = order[depth]
            fc_u = fixed_cut[u]
            core_choices = sorted(avail_cores, key=lambda c: (fc_u[c], c))
            edge_stack.append(
                [depth, curr_cost, rem_vertices, total_rem_cap, core_choices, 0, -1]
            )

        _enter_edge_node(0, zero, n, sum(caps_validated))

        while edge_stack:
            frame = edge_stack[-1]
            depth = frame[0]  # type: ignore[assignment]
            curr_cost = frame[1]  # type: ignore[assignment]
            rem_vertices = frame[2]  # type: ignore[assignment]
            total_rem_cap = frame[3]  # type: ignore[assignment]
            core_choices = frame[4]  # type: ignore[assignment]
            choice_idx = frame[5]  # type: ignore[assignment]
            active_c = frame[6]  # type: ignore[assignment]
            u = order[depth]

            if active_c != -1:
                for nb, ws in sym_nb[u]:
                    if assign[nb] == -1:
                        fc_nb = fixed_cut[nb]
                        for c_other in range(k):
                            if c_other != active_c:
                                fc_nb[c_other] = fc_nb[c_other] - ws
                rem_caps[active_c] += 1
                assign[u] = -1
                frame[6] = -1

            if choice_idx >= len(core_choices):
                edge_stack.pop()
                continue

            c = core_choices[choice_idx]
            frame[5] = choice_idx + 1
            if total_rem_cap - 1 < rem_vertices - 1:
                continue

            assign[u] = c
            rem_caps[c] -= 1
            frame[6] = c
            delta = fixed_cut[u][c]
            for nb, ws in sym_nb[u]:
                if assign[nb] == -1:
                    fc_nb = fixed_cut[nb]
                    for c_other in range(k):
                        if c_other != c:
                            fc_nb[c_other] = fc_nb[c_other] + ws

            _enter_edge_node(depth + 1, curr_cost + delta, rem_vertices - 1, total_rem_cap - 1)

    else:
        star_weights: List[ExactNumber] = []
        star_members: List[Tuple[int, ...]] = []
        vertex_stars: List[List[int]] = [[] for _ in range(n)]
        for v in range(n):
            if digraph.r_exact[v] > 0 and digraph.out_neighbors_strict[v]:
                sid = len(star_weights)
                ev = (v,) + digraph.out_neighbors_strict[v]
                star_weights.append(digraph.r_exact[v])
                star_members.append(ev)
                for u in ev:
                    vertex_stars[u].append(sid)

        num_stars = len(star_weights)
        star_core_counts = [[0] * k for _ in range(num_stars)]
        star_distinct_cores = [0] * num_stars
        star_unassigned = [len(ev) for ev in star_members]
        star_single_core = [-1] * num_stars
        mcast_stack: List[List[object]] = []

        def _enter_mcast_node(depth: int, curr_cost: ExactNumber) -> None:
            nonlocal best_cost, best_map, work_ops
            work_ops += 1

            if depth == n:
                cand_tup = tuple(assign)
                if curr_cost < best_cost or (curr_cost == best_cost and cand_tup < best_map):
                    best_cost = curr_cost
                    best_map = cand_tup
                return

            spill_lb: ExactNumber = zero
            for sid in range(num_stars):
                dc = star_distinct_cores[sid]
                unass = star_unassigned[sid]
                if dc == 1 and unass > 0:
                    c0 = star_single_core[sid]
                    if unass > rem_caps[c0]:
                        spill_lb = spill_lb + star_weights[sid]

            lb = curr_cost + spill_lb
            if lb > best_cost:
                return
            if lb == best_cost and _try_prune_equal_lb():
                return

            u = order[depth]
            u_stars = vertex_stars[u]
            avail_cores = [c for c in range(k) if rem_caps[c] > 0]
            if not avail_cores:
                return

            scored_cores: List[Tuple[ExactNumber, int]] = []
            for c in avail_cores:
                inc: ExactNumber = zero
                for sid in u_stars:
                    if star_core_counts[sid][c] == 0:
                        dc = star_distinct_cores[sid]
                        if dc >= 1:
                            if mode == "multicast_conn" or dc == 1:
                                inc = inc + star_weights[sid]
                scored_cores.append((inc, c))
            scored_cores.sort(key=lambda item: (item[0], item[1]))
            mcast_stack.append([depth, curr_cost, scored_cores, 0, -1, None])

        _enter_mcast_node(0, zero)

        while mcast_stack:
            frame = mcast_stack[-1]
            depth = frame[0]  # type: ignore[assignment]
            curr_cost = frame[1]  # type: ignore[assignment]
            scored_cores = frame[2]  # type: ignore[assignment]
            choice_idx = frame[3]  # type: ignore[assignment]
            active_c = frame[4]  # type: ignore[assignment]
            prev_single = frame[5]  # type: ignore[assignment]
            u = order[depth]
            u_stars = vertex_stars[u]

            if active_c != -1:
                for sid, old_sc in reversed(prev_single):  # type: ignore[arg-type]
                    star_distinct_cores[sid] -= 1
                    star_single_core[sid] = old_sc
                for sid in u_stars:
                    star_core_counts[sid][active_c] -= 1
                    star_unassigned[sid] += 1
                rem_caps[active_c] += 1
                assign[u] = -1
                frame[4] = -1
                frame[5] = None

            if choice_idx >= len(scored_cores):
                mcast_stack.pop()
                continue

            inc, c = scored_cores[choice_idx]
            frame[3] = choice_idx + 1

            assign[u] = c
            rem_caps[c] -= 1
            cur_prev_single: List[Tuple[int, int]] = []
            for sid in u_stars:
                star_unassigned[sid] -= 1
                cnt_before = star_core_counts[sid][c]
                star_core_counts[sid][c] = cnt_before + 1
                if cnt_before == 0:
                    cur_prev_single.append((sid, star_single_core[sid]))
                    dc_before = star_distinct_cores[sid]
                    star_distinct_cores[sid] = dc_before + 1
                    if dc_before == 0:
                        star_single_core[sid] = c
                    else:
                        star_single_core[sid] = -1

            frame[4] = c
            frame[5] = cur_prev_single
            _enter_mcast_node(depth + 1, curr_cost + inc)

    counts = tuple(sum(1 for x in best_map if x == c) for c in range(k))
    return CapacitatedPartitionResult(
        feasible=True,
        optimal_cost=_format_number(best_cost, digraph.is_exact_int, digraph.has_fraction_input),
        mapping=best_map,
        block_counts=counts,
        method="branch_and_bound",
        work_ops=work_ops,
        exact_cost=best_cost,
    )


def solve_capacitated_digraph_partition(
    digraph: GeneralDigraph,
    capacities: Sequence[int],
    mode: str = "multicast_conn",
    use_treewidth_fastpath: bool = True,
    max_tw: int = 4,
) -> CapacitatedPartitionResult:
    """
    Unified exact solver for Capacity-Constrained k-Way General Digraph Partitioning:
      1. Validates integer capacities and returns `feasible=False` if sum(capacities) < n.
      2. Attempts the exact Bounded-Treewidth Nice-TD Dynamic Programming fast path
         when `use_treewidth_fastpath=True` and heuristic min-fill width <= `max_tw`.
      3. Falls back seamlessly to exact Branch-and-Bound for dense/high-treewidth digraphs.
    Note: Both backends guarantee exact global cost optimality, while equal-cost tie-breaking
    differs between Nice-TD DP and Branch-and-Bound (pass `use_treewidth_fastpath=False`
    whenever canonical lexicographic mapping tie-breaking is required).
    """
    if mode not in VALID_CUT_MODES:
        raise ValueError(f"Unknown mode {mode!r}.")
    caps_validated = _validate_capacities(capacities)
    if sum(caps_validated) < digraph.n:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="infeasible_capacity_sum",
            work_ops=1,
            exact_cost=None,
        )
    if use_treewidth_fastpath:
        tw_res = solve_capacitated_treewidth_dp(
            digraph, caps_validated, mode=mode, max_tw=max_tw
        )
        if tw_res is not None:
            return tw_res
    return solve_capacitated_partition_bnb(digraph, caps_validated, mode=mode)


def solve_capacitated_bruteforce(
    digraph: GeneralDigraph,
    capacities: Sequence[int],
    mode: str = "multicast_conn",
) -> CapacitatedPartitionResult:
    """
    Independent O(k^n * (n + m)) exhaustive k^n assignment solver in exact int/Fraction
    arithmetic with lexicographic tie-breaking for ground-truth cross-validation.
    """
    if mode not in VALID_CUT_MODES:
        raise ValueError(f"Unknown mode {mode!r}.")
    caps_validated = _validate_capacities(capacities)
    n = digraph.n
    k = len(caps_validated)
    if sum(caps_validated) < n:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="bruteforce_kn",
            work_ops=0,
            exact_cost=None,
        )

    best_cost: Optional[ExactNumber] = None
    best_map: Optional[Tuple[int, ...]] = None
    checked = 0

    for cand in itertools.product(range(k), repeat=n):
        counts = [0] * k
        ok = True
        for c in cand:
            counts[c] += 1
            if counts[c] > caps_validated[c]:
                ok = False
                break
        if not ok:
            continue
        checked += 1
        cost = _evaluate_capacitated_cost_exact(digraph, cand, k=k, mode=mode)
        if best_cost is None or cost < best_cost:
            best_cost = cost
            best_map = cand

    if best_map is None or best_cost is None:
        return CapacitatedPartitionResult(
            feasible=False,
            optimal_cost=None,
            mapping=None,
            block_counts=None,
            method="bruteforce_kn",
            work_ops=checked,
            exact_cost=None,
        )
    final_counts = tuple(sum(1 for x in best_map if x == c) for c in range(k))
    return CapacitatedPartitionResult(
        feasible=True,
        optimal_cost=_format_number(best_cost, digraph.is_exact_int, digraph.has_fraction_input),
        mapping=best_map,
        block_counts=final_counts,
        method="bruteforce_kn",
        work_ops=checked,
        exact_cost=best_cost,
    )


# ============================================================================
# 6. Built-In Canonical Digraph Families & Exhaustive Cross-Validation Suite
# ============================================================================


def make_directed_cycle(n: int, weight: Number = 1) -> GeneralDigraph:
    if n == 1:
        return GeneralDigraph(1, arcs=[(0, 0, weight)])
    arcs = [(i, (i + 1) % n, weight) for i in range(n)]
    return GeneralDigraph(n, arcs=arcs, vertex_weights=[i + 1 for i in range(n)])


def make_regular_or_random_tournament(n: int, rng: random.Random) -> GeneralDigraph:
    arcs: List[Tuple[int, int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < 0.5:
                arcs.append((u, v, 1))
            else:
                arcs.append((v, u, 1))
    r_weights = [rng.randint(0, 7) for _ in range(n)]
    return GeneralDigraph(n, arcs=arcs, vertex_weights=r_weights)


def make_bidirected_clique(
    n: int, weight: Number = 1, include_loops: bool = False
) -> GeneralDigraph:
    arcs: List[Tuple[int, int, Number]] = []
    for u in range(n):
        for v in range(n):
            if u != v or include_loops:
                arcs.append((u, v, weight))
    return GeneralDigraph(n, arcs=arcs, vertex_weights=[u + 1 for u in range(n)])


def make_reconvergent_diamond_dag(n: int, rng: random.Random) -> GeneralDigraph:
    """Create a layered reconvergent diamond DAG (u -> v1 -> w and u -> v2 -> w)."""
    arcs: List[Tuple[int, int, int]] = []
    for u in range(n):
        for step in (1, 2, 3):
            v = u + step
            if v < n:
                arcs.append((u, v, rng.randint(1, 5)))
    r_weights = [rng.randint(0, 9) for _ in range(n)]
    return GeneralDigraph(n, arcs=arcs, vertex_weights=r_weights)


def make_scc_condensation_digraph(n: int, rng: random.Random) -> GeneralDigraph:
    """Create a multi-SCC cyclic digraph with antiparallel arcs, self-loops, and DAG bridges."""
    g1 = max(1, n // 3)
    g2 = max(1, (2 * n) // 3)
    groups = [list(range(0, g1)), list(range(g1, g2)), list(range(g2, n))]
    groups = [g for g in groups if g]
    arcs: List[Tuple[int, int, int]] = []
    for grp in groups:
        if len(grp) >= 2:
            for idx in range(len(grp)):
                u = grp[idx]
                v = grp[(idx + 1) % len(grp)]
                arcs.append((u, v, rng.randint(2, 6)))
                if rng.random() < 0.4:
                    arcs.append((v, u, rng.randint(1, 5)))
        if rng.random() < 0.35:
            arcs.append((grp[0], grp[0], rng.randint(1, 4)))
    for i in range(len(groups) - 1):
        for u in groups[i]:
            for v in groups[i + 1]:
                if rng.random() < 0.35:
                    arcs.append((u, v, rng.randint(1, 3)))
    r_weights = [rng.randint(0, 10) for _ in range(n)]
    return GeneralDigraph(n, arcs=arcs, vertex_weights=r_weights)


def run_verification_suite(verbose: bool = True) -> Dict[str, int]:
    """
    Execute exhaustive Bell-number B_n and k^n cross-validation plus adversarial
    exact-rational / scale / large-n iterative Nice-TD regression checks. Asserts 0 mismatches.
    """
    rng = random.Random(84305)
    stats = {
        "cpm_bell_instances": 0,
        "modularity_bell_instances": 0,
        "capacitated_kn_instances": 0,
        "lawler_maxflow_instances": 0,
        "tree_dp_consistency_instances": 0,
        "adversarial_regressions": 0,
        "mismatches": 0,
    }

    # ------------------------------------------------------------------
    # Test 1: Exhaustive Bell-number B_n validation of Directed CPM
    #         (n = 1..9, up to B_9 = 21,147 partitions per instance!)
    # ------------------------------------------------------------------
    for n in range(1, 10):
        families: List[GeneralDigraph] = [
            make_directed_cycle(n),
            make_regular_or_random_tournament(n, rng),
            make_scc_condensation_digraph(n, rng),
            make_bidirected_clique(n, include_loops=(n % 2 == 1)),
            make_reconvergent_diamond_dag(n, rng),
        ]
        disc_arcs = [
            (u, v, rng.randint(1, 5))
            for u in range(n)
            for v in range(n)
            if (u % 2 == v % 2) and rng.random() < 0.45
        ]
        families.append(
            GeneralDigraph(n, arcs=disc_arcs, vertex_weights=[rng.randint(0, 5) for _ in range(n)])
        )
        if n <= 8:
            fl_arcs = [
                (u, v, round(rng.uniform(0.1, 3.5), 3))
                for u in range(n)
                for v in range(n)
                if rng.random() < 0.4
            ]
            families.append(GeneralDigraph(n, arcs=fl_arcs))

        for dg in families:
            sccs = strongly_connected_components_topological(dg)
            for i in range(len(sccs)):
                for j in range(i):
                    for u in sccs[i]:
                        for v in sccs[j]:
                            assert dg.w_exact[u][v] == 0, "Backward arc in Tarjan topological SCC order!"

            gammas: List[Number] = (
                [-1, 0, 1, 2, 4] if (dg.is_exact_int and n <= 8) else [0, 0.35, 0.5, 1.25, 3.0]
            )
            if n == 9:
                gammas = [0, 1, 2] if dg.is_exact_int else [0.5, 1.5]

            for gam in gammas:
                for inc_loops in (False, True) if n <= 7 else (False,):
                    res_exact = solve_directed_cpm(dg, gam, include_self_loops=inc_loops)
                    res_bf = solve_directed_cpm_bruteforce(dg, gam, include_self_loops=inc_loops)
                    stats["cpm_bell_instances"] += 1

                    if res_exact.exact_value != res_bf.exact_value or res_exact.rgs != res_bf.rgs:
                        stats["mismatches"] += 1
                        raise AssertionError(
                            f"CPM mismatch at n={n}, gamma={gam}: "
                            f"exact=({res_exact.exact_value}, {res_exact.partition}) vs "
                            f"bf=({res_bf.exact_value}, {res_bf.partition})"
                        )

                    # Verify exact Traag optimality certificate (`tol = 0.0`!)
                    coh, coup = verify_cpm_certificate(dg, res_exact.partition, gam, tol=0.0)
                    if not (coh and coup):
                        stats["mismatches"] += 1
                        raise AssertionError(
                            f"Traag CPM certificate failed at n={n}, gamma={gam}: coh={coh}, coup={coup}"
                        )

            # Verify exact CPM Phase-Transition Theorem & exact rational boundary values on n = 2..8
            if 2 <= n <= 8:
                g_min_f, g_max_f = cpm_phase_thresholds_exact(dg, as_fraction=True)
                assert isinstance(g_min_f, Fraction) and isinstance(g_max_f, Fraction)
                if g_min_f > 0:
                    r_below = solve_directed_cpm(dg, g_min_f / 2)
                    assert r_below.num_clusters == 1, "Expected {V} below gamma_min!"
                r_above = solve_directed_cpm(dg, g_max_f + Fraction(1, 4))
                assert r_above.num_clusters == n, "Expected singletons above gamma_max!"
                if n <= 7:
                    for g_bnd in (g_min_f, g_max_f):
                        rb_ex = solve_directed_cpm(dg, g_bnd)
                        rb_bf = solve_directed_cpm_bruteforce(dg, g_bnd)
                        stats["cpm_bell_instances"] += 1
                        assert rb_ex.exact_value == rb_bf.exact_value and rb_ex.rgs == rb_bf.rgs

    # Tournament Collapse Theorem check (n = 2..7): gamma_min == gamma_max == 1/2
    for n in range(2, 8):
        t_dg = make_regular_or_random_tournament(n, rng)
        g_min_f, g_max_f = cpm_phase_thresholds_exact(t_dg, as_fraction=True)
        assert g_min_f == Fraction(1, 2) and g_max_f == Fraction(1, 2)
        for part in enumerate_set_partitions(n):
            assert cpm_objective(t_dg, part, Fraction(1, 2), as_exact=True) == 0

    # ------------------------------------------------------------------
    # Test 2: Exhaustive Bell-number B_n validation of Leicht-Newman Q_dir
    #         + Sharp Universal Bounds [-1/2, 1 - 1/|P|] + Chirality Check
    # ------------------------------------------------------------------
    for n in range(1, 9):
        for _ in range(3 if n <= 7 else 2):
            dg = make_scc_condensation_digraph(n, rng)
            res_q = solve_directed_modularity(dg)
            res_q_bf = solve_directed_modularity_bruteforce(dg)
            stats["modularity_bell_instances"] += 1
            if res_q.exact_value != res_q_bf.exact_value or res_q.rgs != res_q_bf.rgs:
                stats["mismatches"] += 1
                raise AssertionError(
                    f"Modularity mismatch at n={n}: {res_q.exact_value} vs {res_q_bf.exact_value}"
                )
            if dg.w_tot_exact > 0 and n <= 7:
                for part in enumerate_set_partitions(n):
                    qv = directed_modularity_objective(dg, part, as_fraction=True)
                    assert isinstance(qv, Fraction)
                    upper = Fraction(1) - Fraction(1, len(part))
                    assert Fraction(-1, 2) <= qv <= upper, (
                        f"Q_dir bound violated: qv={qv}, |P|={len(part)}"
                    )

    # Explicit Chirality Separation & Exact Flux-Imbalance Identity Check on C_4
    d_euler = GeneralDigraph.from_unweighted_edges(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    d_chiral = GeneralDigraph.from_unweighted_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)])
    q_euler = solve_directed_modularity(d_euler)
    q_chiral = solve_directed_modularity(d_chiral)
    assert q_euler.exact_value == Fraction(0)
    assert q_chiral.exact_value == Fraction(1, 8)
    assert q_chiral.partition == ((0, 1), (2, 3))

    d_chiral_sym = GeneralDigraph(
        4,
        adj_matrix=[[d_chiral.w[u][v] + d_chiral.w[v][u] for v in range(4)] for u in range(4)],
    )
    m_ch = Fraction(d_chiral.w_tot_exact)
    for part in enumerate_set_partitions(4):
        lhs = directed_modularity_objective(d_chiral, part, as_fraction=True)
        q_ng = directed_modularity_objective(d_chiral_sym, part, as_fraction=True)
        flux_sq = Fraction(0)
        for blk in part:
            bset = set(blk)
            out_cut = sum(
                (Fraction(d_chiral.w_exact[u][v]) for u in blk for v in range(4) if v not in bset),
                Fraction(0),
            )
            in_cut = sum(
                (Fraction(d_chiral.w_exact[v][u]) for u in blk for v in range(4) if v not in bset),
                Fraction(0),
            )
            flux_sq += (out_cut - in_cut) ** 2
        assert lhs == q_ng + flux_sq / (Fraction(4) * m_ch * m_ch)

    # Explicit Basic MQ_1998 Disconnected-Component Merging Pathology Check (K_10^<-> U (10->11))
    k10_edges = [(u, v) for u in range(10) for v in range(10) if u != v] + [(10, 11)]
    dg_mq = GeneralDigraph.from_unweighted_edges(12, k10_edges)
    p_comp: SetPartition = (tuple(range(10)), (10, 11))
    p_merged: SetPartition = (tuple(range(12)),)
    assert bunch_mq_1998_objective(dg_mq, p_comp, as_fraction=True) == Fraction(23, 40)
    assert bunch_mq_1998_objective(dg_mq, p_merged, as_fraction=True) == Fraction(91, 144)
    assert Fraction(91, 144) > Fraction(23, 40)
    assert turbo_mq_objective(dg_mq, p_comp, as_fraction=True) > turbo_mq_objective(
        dg_mq, p_merged, as_fraction=True
    )
    assert cpm_objective(dg_mq, p_comp, Fraction(1, 4), as_exact=True) > cpm_objective(
        dg_mq, p_merged, Fraction(1, 4), as_exact=True
    )
    assert directed_modularity_objective(
        dg_mq, p_comp, as_fraction=True
    ) > directed_modularity_objective(dg_mq, p_merged, as_fraction=True)

    # ------------------------------------------------------------------
    # Test 3: Exhaustive k^n validation of Capacity-Constrained Cut & Multicast
    #         cross-checking Nice-Treewidth DP, Branch-and-Bound, and Brute-Force
    # ------------------------------------------------------------------
    for k, max_n in ((2, 9), (3, 7), (4, 5)):
        for n in range(1, max_n + 1):
            test_digraphs = [
                make_directed_cycle(n),
                make_regular_or_random_tournament(n, rng),
                make_scc_condensation_digraph(n, rng),
                make_bidirected_clique(n),
                make_reconvergent_diamond_dag(n, rng),
            ]
            for dg in test_digraphs:
                cap_list: List[Tuple[int, ...]] = []
                if n >= 2:
                    cap_list.append(tuple([0] * k))  # Infeasible
                zero_cap = tuple([0] + [n] + [0] * (k - 2))
                base_q, base_r = divmod(n, k)
                tight_caps = tuple(base_q + (1 if i < base_r else 0) for i in range(k))
                slack_caps = tuple(c + 1 for c in tight_caps)
                cap_list.extend([zero_cap, tight_caps, slack_caps])

                modes = ("multicast_conn", "edge_cut") if k == 2 else VALID_CUT_MODES
                for caps in cap_list:
                    for mode in modes:
                        res_bnb = solve_capacitated_partition_bnb(dg, caps, mode=mode)
                        res_tw = solve_capacitated_treewidth_dp(dg, caps, mode=mode, max_tw=4)
                        res_bf = solve_capacitated_bruteforce(dg, caps, mode=mode)
                        stats["capacitated_kn_instances"] += 1

                        if res_bnb.feasible != res_bf.feasible:
                            stats["mismatches"] += 1
                            raise AssertionError(f"Feasibility mismatch at n={n}, k={k}, caps={caps}")
                        if res_bf.feasible:
                            if res_bnb.exact_cost != res_bf.exact_cost or res_bnb.mapping != res_bf.mapping:
                                stats["mismatches"] += 1
                                raise AssertionError(
                                    f"BnB mismatch at n={n}, k={k}, mode={mode}: "
                                    f"({res_bnb.exact_cost}, {res_bnb.mapping}) vs "
                                    f"({res_bf.exact_cost}, {res_bf.mapping})"
                                )
                        if res_tw is not None:
                            if res_tw.feasible != res_bf.feasible:
                                stats["mismatches"] += 1
                                raise AssertionError("Treewidth DP feasibility mismatch!")
                            if res_tw.feasible:
                                if res_tw.exact_cost != res_bf.exact_cost:
                                    stats["mismatches"] += 1
                                    raise AssertionError(
                                        f"Treewidth DP cost mismatch at n={n}, k={k}, mode={mode}: "
                                        f"{res_tw.exact_cost} ({res_tw.method}) vs {res_bf.exact_cost}"
                                    )
                                assert res_tw.mapping is not None
                                chk = evaluate_capacitated_cost(
                                    dg, res_tw.mapping, k=k, mode=mode, as_exact=True
                                )
                                assert chk == res_bf.exact_cost
                                for c_idx in range(k):
                                    assert sum(1 for x in res_tw.mapping if x == c_idx) <= caps[c_idx]

    # ------------------------------------------------------------------
    # Test 4: Lawler s-t Max-Flow Unconstrained Terminal Multicast Min-Cut
    #         vs 2^n Brute Force on General Cyclic Digraphs (n = 2..10)
    # ------------------------------------------------------------------
    for n in range(2, 11):
        for _ in range(4):
            dg = make_scc_condensation_digraph(n, rng)
            verts = list(range(n))
            rng.shuffle(verts)
            s0 = [verts[0]]
            s1 = [verts[1]]
            if n >= 5 and rng.random() < 0.5:
                s0.append(verts[2])
                s1.append(verts[3])
            res_flow = solve_unconstrained_terminal_multicast_mincut(dg, s0, s1)
            stats["lawler_maxflow_instances"] += 1
            assert res_flow.feasible and res_flow.exact_cost is not None

            s0_set, s1_set = set(s0), set(s1)
            bf_best: Optional[ExactNumber] = None
            for cand in itertools.product((0, 1), repeat=n):
                if any(cand[u] != 0 for u in s0_set) or any(cand[u] != 1 for u in s1_set):
                    continue
                c_val = _evaluate_capacitated_cost_exact(dg, cand, k=2, mode="multicast_conn")
                if bf_best is None or c_val < bf_best:
                    bf_best = c_val
            assert bf_best is not None
            if res_flow.exact_cost != bf_best:
                stats["mismatches"] += 1
                raise AssertionError(
                    f"Lawler max-flow mismatch at n={n}: {res_flow.exact_cost} vs {bf_best}"
                )

    # ------------------------------------------------------------------
    # Test 5: Exact consistency with existing `tree_partition_dp.solve_tree_dp`
    #         on rooted out-trees (confirming tw(I(T)) <= 1 fast path!)
    # ------------------------------------------------------------------
    from tree_partition_dp import solve_tree_dp

    for n in range(1, 16):
        for _ in range(5):
            children: List[List[int]] = [[] for _ in range(n)]
            arcs = []
            for v in range(1, n):
                p = rng.randint(0, v - 1)
                children[p].append(v)
                arcs.append((p, v, 1))
            r_w = [rng.randint(0, 12) for _ in range(n)]
            b0 = rng.randint(0, n)
            b1 = rng.randint(0, n)

            res_orig = solve_tree_dp(n, children, r_w, b0, b1, root=0)
            dg_tree = GeneralDigraph(n, arcs=arcs, vertex_weights=r_w)
            res_gen = solve_capacitated_digraph_partition(
                dg_tree, (b0, b1), mode="multicast_conn", use_treewidth_fastpath=True
            )
            stats["tree_dp_consistency_instances"] += 1

            assert res_orig.feasible == res_gen.feasible
            if res_orig.feasible:
                assert res_gen.method in ("treewidth_dp(tw=0)", "treewidth_dp(tw=1)")
                assert res_orig.optimal_cost == res_gen.optimal_cost

    # Verify the 7-vertex series-parallel orientation where tw(G_sym(D)) == 2 and tw(I(D)) == 3 <= 2*2+1
    dg_sp7 = GeneralDigraph.from_unweighted_edges(
        7,
        [(1, 0), (3, 4), (3, 0), (5, 1), (4, 2), (0, 6), (0, 2), (3, 6), (5, 2)],
        vertex_weights=[2, 3, 1, 5, 2, 4, 1],
    )
    res_sp_edge = solve_capacitated_treewidth_dp(dg_sp7, (3, 4), mode="edge_cut", max_tw=4)
    res_sp_mcast = solve_capacitated_treewidth_dp(dg_sp7, (3, 4), mode="multicast_conn", max_tw=4)
    res_sp_bf = solve_capacitated_bruteforce(dg_sp7, (3, 4), mode="multicast_conn")
    assert res_sp_edge is not None and res_sp_edge.method == "treewidth_dp(tw=2)"
    assert res_sp_mcast is not None and res_sp_mcast.method == "treewidth_dp(tw=3)"
    assert res_sp_mcast.exact_cost == res_sp_bf.exact_cost

    # ------------------------------------------------------------------
    # Test 6: Adversarial Exact-Arithmetic, Scale, Recursion, and Validation Regressions (F1-F5, F7, F11)
    # ------------------------------------------------------------------
    # F1: Sub-1e-12 strict zero-cost optimum on 3-vertex path (multicast & edge-cut)
    dg_f1_m = GeneralDigraph(3, arcs=[(0, 1, 1.0), (1, 2, 1.0)], vertex_weights=[0.0, 5e-13, 0.0])
    for mode_f1 in ("multicast_conn", "multicast_exit"):
        for r_f1 in (
            solve_capacitated_treewidth_dp(dg_f1_m, (2, 1), mode=mode_f1),
            solve_capacitated_partition_bnb(dg_f1_m, (2, 1), mode=mode_f1),
            solve_capacitated_bruteforce(dg_f1_m, (2, 1), mode=mode_f1),
        ):
            assert r_f1 is not None and r_f1.optimal_cost == 0.0 and r_f1.exact_cost == Fraction(0)
            assert r_f1.mapping == (1, 0, 0) if r_f1.method != "treewidth_dp(tw=1)" else True
    dg_f1_e = GeneralDigraph(3, arcs=[(1, 2, 5e-13)])
    for r_f1e in (
        solve_capacitated_treewidth_dp(dg_f1_e, (2, 1), mode="edge_cut"),
        solve_capacitated_partition_bnb(dg_f1_e, (2, 1), mode="edge_cut"),
        solve_capacitated_bruteforce(dg_f1_e, (2, 1), mode="edge_cut"),
    ):
        assert r_f1e is not None and r_f1e.optimal_cost == 0.0 and r_f1e.exact_cost == Fraction(0)
    stats["adversarial_regressions"] += 1

    # F2: Sub-tolerance CPM incumbent consistency (`((0, 2), (1,))` strictly beats `((0, 1), (2,))`)
    dg_f2 = GeneralDigraph(3, arcs=[(0, 1, 1.0 + 6e-13), (0, 2, 1.0 + 1.2e-12)])
    res_f2 = solve_directed_cpm(dg_f2, 0.5)
    assert res_f2.partition == ((0, 2), (1,))
    assert res_f2.optimal_value == cpm_objective(dg_f2, res_f2.partition, 0.5)
    assert res_f2.exact_value == cpm_objective(dg_f2, res_f2.partition, 0.5, as_exact=True)
    stats["adversarial_regressions"] += 1

    # F3: Dynamic-range 1e16 scale CPM (no float over-pruning of `{0,1,2,4} | {3}`!)
    m_big = 1e16
    s_upper = [m_big, 0.0, -1.0, -1.0, 0.0, 2.0, 2.0, -2.0, 2.0, 0.0]
    arcs_f3: List[Tuple[int, int, float]] = []
    idx_s = 0
    for i in range(5):
        for j in range(i + 1, 5):
            arcs_f3.append((i, j, s_upper[idx_s] + 2.0))
            idx_s += 1
    dg_f3 = GeneralDigraph(5, arcs=arcs_f3)
    res_f3 = solve_directed_cpm(dg_f3, 1.0)
    res_f3_bf = solve_directed_cpm_bruteforce(dg_f3, 1.0)
    assert res_f3.partition == ((0, 1, 2, 4), (3,))
    assert res_f3.exact_value == Fraction(10000000000000003)
    assert res_f3.exact_value == res_f3_bf.exact_value
    stats["adversarial_regressions"] += 1

    # F4: Dinic sub-1e-12 residual capacity preservation (`1e-13 < 5e-13`)
    dg_f4 = GeneralDigraph(3, arcs=[(0, 1, 1.0), (1, 2, 1.0)], vertex_weights=[5e-13, 1e-13, 0.0])
    res_f4 = solve_unconstrained_terminal_multicast_mincut(dg_f4, [0], [2])
    assert res_f4.mapping == (0, 0, 1)
    assert res_f4.exact_cost == Fraction(1e-13)
    assert res_f4.optimal_cost == 1e-13
    stats["adversarial_regressions"] += 1

    # F5: Large self-loop 1e20 + 1.0 off-diagonal arc (zero catastrophic cancellation)
    dg_f5 = GeneralDigraph(2, arcs=[(0, 0, 1e20), (0, 1, 1.0)])
    assert dg_f5.w_off == 1.0 and dg_f5.w_off_exact == Fraction(1)
    _, w_in_off_f5, w_out_f5 = compute_in_out_weights(dg_f5, ((0, 1),))
    assert w_in_off_f5 == 1.0 and w_out_f5 == 0.0
    res_f5 = solve_directed_cpm(dg_f5, 0.0, include_self_loops=False)
    assert res_f5.optimal_value == 1.0 and res_f5.exact_value == Fraction(1)
    stats["adversarial_regressions"] += 1

    # F7: Deep path n = 1100 iterative Nice-TD & iterative Tarjan SCC (zero RecursionError)
    n_deep = 1100
    dg_f7 = GeneralDigraph(n_deep, arcs=[(i, i + 1, 1) for i in range(n_deep - 1)])
    sccs_f7 = strongly_connected_components_topological(dg_f7)
    assert len(sccs_f7) == n_deep
    res_f7 = solve_capacitated_treewidth_dp(dg_f7, [550, 550], mode="edge_cut", max_tw=1)
    assert res_f7 is not None and res_f7.feasible and res_f7.optimal_cost == 1
    assert res_f7.block_counts == (550, 550)
    res_f7_m = solve_capacitated_treewidth_dp(dg_f7, [550, 550], mode="multicast_conn", max_tw=1)
    assert res_f7_m is not None and res_f7_m.feasible and res_f7_m.optimal_cost == 1
    assert res_f7_m.block_counts == (550, 550)
    stats["adversarial_regressions"] += 1

    # F11: Giant integer 10**400 CPM + strict rejection of fractional capacities / NaN / inf / bool
    dg_f11 = GeneralDigraph(3, arcs=[(0, 1, 10**400), (1, 2, 1)])
    res_f11 = solve_directed_cpm(dg_f11, 10)
    assert res_f11.partition == ((0, 1), (2,))
    assert res_f11.optimal_value == 10**400 - 20
    for bad_call in (
        lambda: solve_capacitated_partition_bnb(dg_f11, [0.5, 2.5]),  # type: ignore[list-item]
        lambda: solve_capacitated_treewidth_dp(dg_f11, [True, 2]),  # type: ignore[list-item]
        lambda: GeneralDigraph(2, arcs=[(0, 1, float("nan"))]),
        lambda: GeneralDigraph(2, arcs=[(0, 1, float("inf"))]),
        lambda: GeneralDigraph(2, arcs=[(0, 1, True)]),  # type: ignore[list-item]
        lambda: solve_directed_cpm(dg_f11, float("nan")),
    ):
        caught = False
        try:
            bad_call()
        except (TypeError, ValueError):
            caught = True
        assert caught, "Expected strict validation error on invalid input!"
    stats["adversarial_regressions"] += 1

    # R2-2b: Mixed 10**400 + float inputs/outputs preserve exact int/Fraction without OverflowError or inf
    dg_r2_a = GeneralDigraph(3, arcs=[(0, 1, 10**400)])
    res_r2_a = solve_directed_cpm(dg_r2_a, 0.5)
    assert res_r2_a.partition == ((0, 1), (2,))
    assert res_r2_a.optimal_value == 10**400 - 1 and isinstance(res_r2_a.optimal_value, int)
    assert res_r2_a.exact_value == Fraction(10**400 - 1)
    dg_r2_b = GeneralDigraph(3, arcs=[(0, 1, 10**400), (1, 2, 0.5)])
    assert dg_r2_b.w[0][1] == 10**400 and dg_r2_b.w[1][2] == 0.5
    res_r2_b = solve_directed_cpm(dg_r2_b, 0.125)
    assert res_r2_b.partition == ((0, 1, 2),)
    assert res_r2_b.exact_value == Fraction(4 * 10**400 - 1, 4)
    assert res_r2_b.optimal_value == Fraction(4 * 10**400 - 1, 4)
    gmin_r2, gmax_r2 = cpm_phase_thresholds_exact(dg_r2_b)
    assert gmin_r2 == 0.125 and gmax_r2 == 5 * 10**399
    mq_r2 = bunch_mq_1998_objective(dg_r2_b, ((0, 1, 2),))
    assert mq_r2 == Fraction(2 * 10**400 + 1, 18)
    dg_r2_u = GeneralDigraph(4, arcs=[(0, 1, 10**400), (2, 3, 0.5)])
    q_r2 = solve_directed_modularity(dg_r2_u)
    assert q_r2.exact_value is not None and q_r2.exact_value > 0 and q_r2.optimal_value == q_r2.exact_value
    stats["adversarial_regressions"] += 1

    # R2-3: Iterative Dinic blocking-flow (depth 3n = 1500) & iterative BnB (n = 1100)
    dg_dinic_500 = GeneralDigraph(500, arcs=[(i, i + 1, 1) for i in range(499)])
    res_dinic_500 = solve_unconstrained_terminal_multicast_mincut(dg_dinic_500, [0], [499])
    assert res_dinic_500.feasible and res_dinic_500.optimal_cost == 1
    dg_empty_1100 = GeneralDigraph(1100)
    res_bnb_e1100 = solve_capacitated_partition_bnb(dg_empty_1100, [550, 550], mode="edge_cut")
    assert res_bnb_e1100.feasible and res_bnb_e1100.optimal_cost == 0
    assert res_bnb_e1100.mapping == (0,) * 550 + (1,) * 550
    res_bnb_m1100 = solve_capacitated_partition_bnb(dg_empty_1100, [550, 550], mode="multicast_conn")
    assert res_bnb_m1100.feasible and res_bnb_m1100.optimal_cost == 0
    assert res_bnb_m1100.mapping == (0,) * 550 + (1,) * 550
    dg_arc_1100 = GeneralDigraph(1100, arcs=[(549, 550, 1)])
    res_bnb_a1100 = solve_capacitated_partition_bnb(dg_arc_1100, [550, 550], mode="edge_cut")
    assert res_bnb_a1100.feasible and res_bnb_a1100.optimal_cost == 0
    assert res_bnb_a1100.mapping == (0,) * 549 + (1, 1, 0) + (1,) * 548
    first_3_parts = list(itertools.islice(enumerate_set_partitions(1100), 3))
    assert len(first_3_parts) == 3
    stats["adversarial_regressions"] += 1

    # R3-1: Lossless induced_subgraph from w_exact / r_exact when parallel float arcs sum past 2^53
    dg_r3_1 = GeneralDigraph(2, arcs=[(0, 1, 1e16), (0, 1, 1.0)])
    assert dg_r3_1.w_exact[0][1] == Fraction(10000000000000001)
    ind_r3_1 = dg_r3_1.induced_subgraph([0, 1])
    assert ind_r3_1.w_exact[0][1] == Fraction(10000000000000001)
    assert ind_r3_1.is_exact_int == dg_r3_1.is_exact_int
    assert ind_r3_1.has_fraction_input == dg_r3_1.has_fraction_input
    gam_r3_1 = Fraction(20000000000000001, 4)
    res_orig_r3 = solve_directed_cpm(dg_r3_1, gam_r3_1)
    res_ind_r3 = solve_directed_cpm(ind_r3_1, gam_r3_1)
    assert res_orig_r3.partition == ((0, 1),) and res_ind_r3.partition == ((0, 1),)
    assert res_orig_r3.exact_value == Fraction(1, 2) and res_ind_r3.exact_value == Fraction(1, 2)
    assert res_orig_r3.optimal_value == 0.5 and res_ind_r3.optimal_value == 0.5
    stats["adversarial_regressions"] += 1

    # R3-2: O(1) int.bit_count() & effective-core k_eff in Nice-TD DP (no 2^k table allocation at k = 100)
    res_r3_2e = solve_capacitated_treewidth_dp(
        GeneralDigraph(1), [0] * 99 + [1], mode="edge_cut", max_tw=0
    )
    assert res_r3_2e is not None and res_r3_2e.feasible and res_r3_2e.optimal_cost == 0
    assert res_r3_2e.mapping == (99,)
    res_r3_2m = solve_capacitated_treewidth_dp(
        GeneralDigraph(2, arcs=[(0, 1, 1)]), [0] * 98 + [1, 1], mode="multicast_conn", max_tw=1
    )
    assert res_r3_2m is not None and res_r3_2m.feasible and res_r3_2m.optimal_cost == 1
    assert set(res_r3_2m.mapping or ()) == {98, 99}
    stats["adversarial_regressions"] += 1

    if verbose:
        print("=" * 74)
        print("GENERAL DIGRAPH OPTIMAL PARTITIONING — EXHAUSTIVE VERIFICATION REPORT")
        print("=" * 74)
        print(f"  [1] Directed CPM vs Bell-number B_n brute force (n=1..9):  {stats['cpm_bell_instances']:5d} PASS")
        print(f"  [2] Leicht-Newman Q_dir vs B_n brute force + [-1/2, 1-1/k]: {stats['modularity_bell_instances']:5d} PASS")
        print(f"  [3] Capacitated Cut & Multicast (TW-DP + BnB vs k^n BF):   {stats['capacitated_kn_instances']:5d} PASS")
        print(f"  [4] Lawler s-t Max-Flow Unconstrained Multicast vs 2^n BF: {stats['lawler_maxflow_instances']:5d} PASS")
        print(f"  [5] Rooted Out-Tree Consistency w/ tree_partition_dp.py:   {stats['tree_dp_consistency_instances']:5d} PASS")
        print(f"  [6] Basic MQ_1998 Disconnected Pathology & Q_dir Chirality:      PASS")
        print(f"  [7] Adversarial Regressions (F1-F5, F7 n=1100, F11 10^400): {stats['adversarial_regressions']:5d} PASS")
        print("-" * 74)
        print(f"  TOTAL MISMATCHES: {stats['mismatches']}")
        print("=" * 74)

    return stats


if __name__ == "__main__":
    run_verification_suite(verbose=True)
