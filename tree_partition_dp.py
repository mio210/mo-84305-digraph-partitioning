"""
Exact Tree Dynamic Programming Solver for Two-Core Directed Tree Optimal Partitioning
(Multicast / Hypergraph Source-Cut Cost Model — Left to Solve #84305 Tree Specialization).

Mathematical Model
------------------
Given:
  - A directed rooted tree T = (V, E) on V = {0, 1, ..., n-1}, rooted at `root`,
    with directed edges (v -> u) for each u in children[v].
  - Non-negative finite vertex weights r_v >= 0 (representing calibration spike counts).
  - Integer core capacities B_0 >= 0, B_1 >= 0 (each vertex occupies 1 unit of capacity).

Feasible mappings:
  P : V -> {0, 1} such that |{v : P(v) == 0}| <= B_0 and |{v : P(v) == 1}| <= B_1.

Objective to minimize:
  C(P) = sum_{v in V} r_v * 1{ exists u in children[v] : P(u) != P(v) }.

Exact Arithmetic Guarantee:
  Integer weights use exact arbitrary-precision Python `int` arithmetic; floating-point
  and rational (`fractions.Fraction`) weights are converted to exact `Fraction` values
  internally with zero comparison tolerance (`eps = 0`), preventing sub-tolerance
  improvement loss or floating-point rounding drift.

Complexity:
  Time:  O(n * (1 + min(n, B_0))) <= O(n^2) arithmetic operations
  Space: O(n * (1 + min(n, B_0))) <= O(n^2) states

Deterministic Tie-Breaking Rule (Canonical DP Priority):
  1. Prefix merge at (v, i, c, f_new, k):
     Iterate (f_prev in (0, 1), c_u in (0, 1), k_1 descending from max to min)
     so k_2 = k - k_1; update strictly on exact `<` (`candidate_cost < current_best`).
     (Preferring smaller f_prev, smaller child core c_u, and larger prefix core-0 count k_1.)
  2. Subtree finalization at (v, c, k):
     Check f = 0 before f = 1; update strictly on exact `<` (prefers no cross-core cut f = 0 on ties).
  3. Root selection over feasible k in [max(0, n - B_1), min(n, B_0)] and c in (0, 1):
     Iterate c in (0, 1) and k descending from min(n, B_0) down to max(0, n - B_1);
     update strictly on exact `<` (prefers root on core 0 and larger core-0 utilization k on ties).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import List, Optional, Sequence, Tuple, Union

Number = Union[int, float, Fraction]
ExactNumber = Union[int, Fraction]


@dataclass(frozen=True)
class PartitionResult:
    feasible: bool
    optimal_cost: Optional[Number]
    mapping: Optional[Tuple[int, ...]]  # mapping[v] in {0, 1}
    core0_count: Optional[int]
    core1_count: Optional[int]
    # In solve_tree_dp: counts reachable (c, f_prev, c_u, k_1, k_2) inner merge transitions (<= 8 * Sigma(T, K));
    # in solve_bruteforce: equals 2^n enumerated assignments.
    dp_merge_ops: int = 0


def _is_strict_int(val: object) -> bool:
    """Return True iff `val` is an integer and not a boolean."""
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_capacities(B0: int, B1: int) -> None:
    """Ensure B0 and B1 are true integers (rejecting booleans and floats)."""
    if not (_is_strict_int(B0) and _is_strict_int(B1)):
        raise ValueError("Capacities B0 and B1 must be integers (booleans and floats are not allowed).")


def _validate_and_convert_weights(
    n: int,
    weights: Sequence[Number],
) -> Tuple[str, List[ExactNumber], ExactNumber]:
    """
    Validate finite non-negative weights of length `n` and convert to exact arithmetic.

    Returns `(weight_kind, exact_weights, zero)` where `weight_kind` is one of
    `"int"`, `"fraction"`, or `"float"`.
    """
    if len(weights) != n:
        raise ValueError(f"weights length {len(weights)} != n ({n}).")

    has_float = False
    has_fraction = False
    for v, w in enumerate(weights):
        if isinstance(w, bool):
            raise ValueError(f"Boolean weight weights[{v}] = {w} is invalid; expected numeric r_v >= 0.")
        if isinstance(w, int):
            if w < 0:
                raise ValueError(f"Negative weight weights[{v}] = {w} violates r_v >= 0.")
        elif isinstance(w, Fraction):
            if w < 0:
                raise ValueError(f"Negative weight weights[{v}] = {w} violates r_v >= 0.")
            has_fraction = True
        elif isinstance(w, float):
            if not math.isfinite(w):
                raise ValueError(f"Non-finite weight weights[{v}] = {w} violates finite r_v >= 0.")
            if w < 0.0:
                raise ValueError(f"Negative weight weights[{v}] = {w} violates r_v >= 0.")
            has_float = True
        else:
            raise ValueError(f"Unsupported weight type at weights[{v}]: {type(w).__name__}.")

    if not has_float and not has_fraction:
        return "int", [int(w) for w in weights], 0
    if has_float:
        return "float", [Fraction(w) for w in weights], Fraction(0)
    return "fraction", [Fraction(w) for w in weights], Fraction(0)


def _format_cost(exact_cost: ExactNumber, weight_kind: str) -> Number:
    """
    Convert internal exact cost back to the caller's numeric type.

    If `weight_kind == "float"` but `float(exact_cost)` overflows IEEE-754 binary64
    (or underflows a strictly positive exact cost to `0.0`), preserve the exact
    `int` (when integral) or `Fraction` value so a finite feasible cost is never
    corrupted into `inf` or `0.0`.
    """
    if weight_kind == "int":
        return int(exact_cost)
    if weight_kind == "float":
        try:
            as_float = float(exact_cost)
            if math.isfinite(as_float) and (as_float != 0.0 or exact_cost == 0):
                return as_float
        except OverflowError:
            pass
        if isinstance(exact_cost, Fraction):
            if exact_cost.denominator == 1:
                return int(exact_cost.numerator)
            return exact_cost
        return int(exact_cost)
    return exact_cost


def validate_rooted_tree(
    n: int,
    children: Sequence[Sequence[int]],
    root: int = 0,
) -> None:
    """Verify that `children` defines a valid directed rooted tree on {0, ..., n-1}."""
    if not _is_strict_int(n) or n <= 0:
        raise ValueError(f"Number of vertices n must be a positive integer, got {n!r}.")
    if len(children) != n:
        raise ValueError(f"children list length {len(children)} != n ({n}).")
    if not _is_strict_int(root) or not (0 <= root < n):
        raise ValueError(f"Invalid root index {root!r} for n={n}.")

    in_degree = [0] * n
    for v in range(n):
        seen_local = set()
        for u in children[v]:
            if not _is_strict_int(u) or not (0 <= u < n):
                raise ValueError(f"Child index {u!r} of vertex {v} out of range [0, {n-1}].")
            if u == v:
                raise ValueError(f"Self-loop detected at vertex {v}.")
            if u in seen_local:
                raise ValueError(f"Duplicate directed edge ({v} -> {u}).")
            seen_local.add(u)
            in_degree[u] += 1

    if in_degree[root] != 0:
        raise ValueError(f"Root {root} has non-zero in-degree {in_degree[root]}.")
    for v in range(n):
        if v != root and in_degree[v] != 1:
            raise ValueError(
                f"Vertex {v} has in-degree {in_degree[v]} != 1; structure is not a rooted tree."
            )

    # Check reachability from root (excludes disconnected cycles).
    visited = [False] * n
    stack = [root]
    visited[root] = True
    count = 0
    while stack:
        curr = stack.pop()
        count += 1
        for nxt in children[curr]:
            if visited[nxt]:
                raise ValueError(f"Cycle or reconvergent path detected at vertex {nxt}.")
            visited[nxt] = True
            stack.append(nxt)
    if count != n:
        raise ValueError(f"Graph is disconnected: only {count}/{n} vertices reachable from root {root}.")


def compute_partition_cost(
    children: Sequence[Sequence[int]],
    weights: Sequence[Number],
    mapping: Sequence[int],
) -> Number:
    """Directly evaluate C(P) = sum_v r_v * 1{exists u in children(v), P(u) != P(v)} in exact arithmetic."""
    n = len(children)
    if len(weights) != n or len(mapping) != n:
        raise ValueError("Dimension mismatch among children, weights, and mapping.")
    weight_kind, exact_weights, zero = _validate_and_convert_weights(n, weights)
    for v, pv in enumerate(mapping):
        if not _is_strict_int(pv) or pv not in (0, 1):
            raise ValueError(f"Invalid core assignment P({v}) = {pv!r}; expected 0 or 1.")

    total: ExactNumber = zero
    for v in range(n):
        pv = mapping[v]
        if any(mapping[u] != pv for u in children[v]):
            total += exact_weights[v]
    return _format_cost(total, weight_kind)


def solve_tree_dp(
    n: int,
    children: Sequence[Sequence[int]],
    weights: Sequence[Number],
    B0: int,
    B1: int,
    root: int = 0,
) -> PartitionResult:
    """
    Exact O(n * (1 + min(n, B0))) Prefix-Automaton Tree Dynamic Programming solver (Route A).

    States
    ------
    - Prefix table at node v after merging first i children u_1, ..., u_i:
        pref[v][i][c][f][k]
      where:
        c in {0, 1} : core assigned to subtree root v (P(v) = c)
        f in {0, 1} : 1 iff exists j in {1..i} such that P(u_j) != c
        k in {0 .. min(S_i, K)} : number of vertices in {v} U T_{u_1} U ... U T_{u_i} on core 0,
                                  where K = min(n, B0).
      Value stores minimum internal multicast cost among vertices w in (prefix \\ {v}).

    - Subtree table at node v:
        dp[v][c][k] = min_{f in {0, 1}} (pref[v][d_v][c][f][k] + f * r_v).
      Note that r_v is charged exclusively at this single finalization step when f == 1.
    """
    validate_rooted_tree(n, children, root=root)
    weight_kind, exact_weights, zero = _validate_and_convert_weights(n, weights)
    _validate_capacities(B0, B1)

    if B0 < 0 or B1 < 0:
        return PartitionResult(False, None, None, None, None, 0)

    k_min_root = max(0, n - B1)
    k_max_root = min(n, B0)
    if k_min_root > k_max_root:
        return PartitionResult(False, None, None, None, None, 0)

    # Iterative post-order DFS ordering so arbitrarily deep trees cannot overflow call stack.
    post_order: List[int] = []
    stack: List[Tuple[int, bool]] = [(root, False)]
    while stack:
        v, processed = stack.pop()
        if processed:
            post_order.append(v)
        else:
            stack.append((v, True))
            for u in reversed(children[v]):
                stack.append((u, False))

    K = k_max_root  # Global upper bound min(n, B0) on core-0 count in any valid global partition
    subtree_size = [1] * n

    # dp[v][c][k] (`None` represents unreachable / +infinity) and dp_choice_f[v][c][k] -> chosen f in {0, 1}
    dp: List[List[List[Optional[ExactNumber]]]] = [[[], []] for _ in range(n)]
    dp_choice_f: List[List[List[int]]] = [[[], []] for _ in range(n)]

    # back_ptr[v][i][c][f][k] = (f_prev, c_u, k_1, k_2) for i = 1 .. d_v
    back_ptr: List[List[List[List[List[Optional[Tuple[int, int, int, int]]]]]]] = [
        [] for _ in range(n)
    ]

    merge_ops = 0

    for v in post_order:
        ch = children[v]

        # Base case i = 0: prefix contains only {v} (S_0 = 1).
        # c = 0 => k = 1 (if 1 <= K), f = 0, internal cost = 0.
        # c = 1 => k = 0, f = 0, internal cost = 0.
        cur_S = 1
        cur_cap = min(cur_S, K)
        pref_curr: List[List[List[Optional[ExactNumber]]]] = [
            [[None] * (cur_cap + 1) for _ in range(2)] for _ in range(2)
        ]
        if 1 <= cur_cap:
            pref_curr[0][0][1] = zero
        pref_curr[1][0][0] = zero

        v_back: List[List[List[List[Optional[Tuple[int, int, int, int]]]]]] = []

        for u in ch:
            s_u = subtree_size[u]
            cap_prev = cur_cap
            cap_u = min(s_u, K)
            next_S = cur_S + s_u
            next_cap = min(next_S, K)

            pref_next: List[List[List[Optional[ExactNumber]]]] = [
                [[None] * (next_cap + 1) for _ in range(2)] for _ in range(2)
            ]
            step_ptr: List[List[List[Optional[Tuple[int, int, int, int]]]]] = [
                [[None] * (next_cap + 1) for _ in range(2)] for _ in range(2)
            ]

            dp_u = dp[u]

            # Canonical deterministic iteration order:
            # c in (0, 1), f_prev in (0, 1), c_u in (0, 1), k_1 descending, k_2 ascending
            for c in (0, 1):
                for f_prev in (0, 1):
                    arr_prev = pref_curr[c][f_prev]
                    for c_u in (0, 1):
                        f_new = 1 if (f_prev == 1 or c_u != c) else 0
                        arr_u = dp_u[c_u]
                        arr_dst = pref_next[c][f_new]
                        ptr_dst = step_ptr[c][f_new]

                        for k_1 in range(cap_prev, -1, -1):
                            val_prev = arr_prev[k_1]
                            if val_prev is None:
                                continue
                            max_k2 = min(cap_u, next_cap - k_1)
                            for k_2 in range(0, max_k2 + 1):
                                merge_ops += 1
                                val_u = arr_u[k_2]
                                if val_u is None:
                                    continue
                                k_new = k_1 + k_2
                                cand = val_prev + val_u
                                curr = arr_dst[k_new]
                                if curr is None or cand < curr:
                                    arr_dst[k_new] = cand
                                    ptr_dst[k_new] = (f_prev, c_u, k_1, k_2)

            v_back.append(step_ptr)
            pref_curr = pref_next
            cur_S = next_S
            cur_cap = next_cap

        subtree_size[v] = cur_S
        back_ptr[v] = v_back

        # Finalize subtree table dp[v][c][k]: charge r_v AT MOST ONCE (iff final f == 1).
        r_v = exact_weights[v]
        for c in (0, 1):
            dp_c: List[Optional[ExactNumber]] = [None] * (cur_cap + 1)
            choice_c = [-1] * (cur_cap + 1)
            for k in range(cur_cap + 1):
                # Check f = 0 before f = 1 (canonical tie-breaking prefers f = 0).
                val0 = pref_curr[c][0][k]
                if val0 is not None:
                    dp_c[k] = val0
                    choice_c[k] = 0
                val1 = pref_curr[c][1][k]
                if val1 is not None:
                    cand1 = val1 + r_v
                    curr = dp_c[k]
                    if curr is None or cand1 < curr:
                        dp_c[k] = cand1
                        choice_c[k] = 1
            dp[v][c] = dp_c
            dp_choice_f[v][c] = choice_c

    # Select optimal feasible root state (c*, k*) with k in [k_min_root, k_max_root].
    best_cost: Optional[ExactNumber] = None
    best_root_state: Optional[Tuple[int, int]] = None
    for c in (0, 1):
        for k in range(k_max_root, k_min_root - 1, -1):
            cand = dp[root][c][k]
            if cand is not None and (best_cost is None or cand < best_cost):
                best_cost = cand
                best_root_state = (c, k)

    if best_root_state is None or best_cost is None:
        return PartitionResult(False, None, None, None, None, merge_ops)

    # Backtrack optimal assignment P* top-down in O(n) steps.
    mapping = [-1] * n
    bt_stack: List[Tuple[int, int, int]] = [(root, best_root_state[0], best_root_state[1])]
    while bt_stack:
        v, c, k = bt_stack.pop()
        mapping[v] = c
        f_curr = dp_choice_f[v][c][k]
        if f_curr not in (0, 1):
            raise RuntimeError(f"Internal backtracking error at vertex {v}, state (c={c}, k={k}).")
        k_curr = k
        ch = children[v]
        for idx in range(len(ch) - 1, -1, -1):
            u = ch[idx]
            ptr = back_ptr[v][idx][c][f_curr][k_curr]
            if ptr is None:
                raise RuntimeError(
                    f"Missing backpointer at vertex {v}, child_idx={idx}, state=(c={c}, f={f_curr}, k={k_curr})."
                )
            f_prev, c_u, k_1, k_2 = ptr
            bt_stack.append((u, c_u, k_2))
            f_curr = f_prev
            k_curr = k_1

        # Verify base-case invariant at i = 0 (prefix = {v}).
        expected_k0 = 1 if c == 0 else 0
        if f_curr != 0 or k_curr != expected_k0:
            raise RuntimeError(
                f"Base-case invariant violated at vertex {v}: got (f={f_curr}, k={k_curr}), "
                f"expected (f=0, k={expected_k0})."
            )

    core0_cnt = sum(1 for c in mapping if c == 0)
    core1_cnt = n - core0_cnt
    return PartitionResult(
        feasible=True,
        optimal_cost=_format_cost(best_cost, weight_kind),
        mapping=tuple(mapping),
        core0_count=core0_cnt,
        core1_count=core1_cnt,
        dp_merge_ops=merge_ops,
    )


def _min_optional(a: Optional[ExactNumber], b: Optional[ExactNumber]) -> Optional[ExactNumber]:
    if a is None:
        return b
    if b is None:
        return a
    return a if a <= b else b


def solve_tree_dp_monochromatic(
    n: int,
    children: Sequence[Sequence[int]],
    weights: Sequence[Number],
    B0: int,
    B1: int,
    root: int = 0,
) -> Optional[Number]:
    """
    Alternative Flag-Free Monochromatic-Relaxation DP (Route B, exploits r_v >= 0).
    Computes the optimal cost using two 1D min-plus convolutions per node without flag f:
      M_v[c][k] = min cost when all children u_j are forced onto core c
      A_v[c][k] = min cost when children u_j independently take optimal cores in {0, 1}
      dp[v][c][k] = M_v[c][k]                        if children[v] is empty
                  = min(M_v[c][k], A_v[c][k] + r_v)  otherwise.
    Returns optimal cost or None if infeasible.
    """
    validate_rooted_tree(n, children, root=root)
    weight_kind, exact_weights, zero = _validate_and_convert_weights(n, weights)
    _validate_capacities(B0, B1)

    if B0 < 0 or B1 < 0:
        return None
    k_min_root = max(0, n - B1)
    k_max_root = min(n, B0)
    if k_min_root > k_max_root:
        return None

    K = k_max_root

    post_order: List[int] = []
    stack: List[Tuple[int, bool]] = [(root, False)]
    while stack:
        v, processed = stack.pop()
        if processed:
            post_order.append(v)
        else:
            stack.append((v, True))
            for u in reversed(children[v]):
                stack.append((u, False))

    subtree_size = [1] * n
    dp: List[List[List[Optional[ExactNumber]]]] = [[[], []] for _ in range(n)]

    for v in post_order:
        ch = children[v]
        cur_S = 1
        cur_cap = min(cur_S, K)

        M: List[List[Optional[ExactNumber]]] = [[None] * (cur_cap + 1) for _ in range(2)]
        A: List[List[Optional[ExactNumber]]] = [[None] * (cur_cap + 1) for _ in range(2)]
        if 1 <= cur_cap:
            M[0][1] = zero
            A[0][1] = zero
        M[1][0] = zero
        A[1][0] = zero

        for u in ch:
            s_u = subtree_size[u]
            cap_prev = cur_cap
            cap_u = min(s_u, K)
            next_S = cur_S + s_u
            next_cap = min(next_S, K)

            M_next: List[List[Optional[ExactNumber]]] = [[None] * (next_cap + 1) for _ in range(2)]
            A_next: List[List[Optional[ExactNumber]]] = [[None] * (next_cap + 1) for _ in range(2)]
            best_u = [_min_optional(dp[u][0][k2], dp[u][1][k2]) for k2 in range(cap_u + 1)]

            for c in (0, 1):
                for k1 in range(cap_prev + 1):
                    m1 = M[c][k1]
                    a1 = A[c][k1]
                    if m1 is None and a1 is None:
                        continue
                    max_k2 = min(cap_u, next_cap - k1)
                    for k2 in range(max_k2 + 1):
                        du_ck2 = dp[u][c][k2]
                        if m1 is not None and du_ck2 is not None:
                            cand_m = m1 + du_ck2
                            curr_m = M_next[c][k1 + k2]
                            if curr_m is None or cand_m < curr_m:
                                M_next[c][k1 + k2] = cand_m
                        bu_k2 = best_u[k2]
                        if a1 is not None and bu_k2 is not None:
                            cand_a = a1 + bu_k2
                            curr_a = A_next[c][k1 + k2]
                            if curr_a is None or cand_a < curr_a:
                                A_next[c][k1 + k2] = cand_a

            M, A = M_next, A_next
            cur_S, cur_cap = next_S, next_cap

        subtree_size[v] = cur_S
        r_v = exact_weights[v]
        for c in (0, 1):
            if not ch:
                dp[v][c] = M[c]
            else:
                dp[v][c] = [
                    _min_optional(M[c][k], (A[c][k] + r_v) if A[c][k] is not None else None)
                    for k in range(cur_cap + 1)
                ]

    ans: Optional[ExactNumber] = None
    for c in (0, 1):
        for k in range(k_min_root, k_max_root + 1):
            val = dp[root][c][k]
            if val is not None and (ans is None or val < ans):
                ans = val
    return None if ans is None else _format_cost(ans, weight_kind)


def solve_bruteforce(
    n: int,
    children: Sequence[Sequence[int]],
    weights: Sequence[Number],
    B0: int,
    B1: int,
    root: int = 0,
) -> PartitionResult:
    """
    Independent O(n * 2^n) exhaustive enumeration over all 2^n vertex assignments
    in exact arithmetic for cross-validating the tree DP solver on small trees.
    """
    validate_rooted_tree(n, children, root=root)
    weight_kind, exact_weights, zero = _validate_and_convert_weights(n, weights)
    _validate_capacities(B0, B1)

    if B0 < 0 or B1 < 0 or max(0, n - B1) > min(n, B0):
        return PartitionResult(False, None, None, None, None, 0)

    best_cost: Optional[ExactNumber] = None
    best_mapping: Optional[Tuple[int, ...]] = None

    for mask in range(1 << n):
        # Bit `v` == 0 => core 0; bit `v` == 1 => core 1.
        core1_cnt = mask.bit_count()
        core0_cnt = n - core1_cnt
        if core0_cnt > B0 or core1_cnt > B1:
            continue
        mapping = tuple((mask >> v) & 1 for v in range(n))
        cost: ExactNumber = zero
        for v in range(n):
            pv = mapping[v]
            if any(mapping[u] != pv for u in children[v]):
                cost += exact_weights[v]
        if best_cost is None or cost < best_cost:
            best_cost = cost
            best_mapping = mapping

    if best_mapping is None or best_cost is None:
        return PartitionResult(False, None, None, None, None, 0)

    c0 = sum(1 for x in best_mapping if x == 0)
    return PartitionResult(
        feasible=True,
        optimal_cost=_format_cost(best_cost, weight_kind),
        mapping=best_mapping,
        core0_count=c0,
        core1_count=n - c0,
        dp_merge_ops=1 << n,
    )
