# Directed Graph Optimal Vertex Partitioning (MO #84305) & Two-Core Tree SNN Multicast Mapping

Exact mathematical proofs, general directed graph solvers, two-core rooted-tree LIF spiking neural network (SNN) verification, and machine-checked **Lean 4.33.1 + Mathlib v4.33.1** formalizations addressing [MathOverflow #84305](https://mathoverflow.net/questions/84305) ([Left to Solve `mo-84305`](https://lefttosolve.com/p/mo-84305)) and its neuromorphic multicast partitioning specialization ([goal.md](goal.md)).

## Overview of Contributions

1. **Two-Core Rooted-Tree Multicast Partitioning & LIF SNN Verification** ([SOLUTION.md](SOLUTION.md), [tree_partition_dp.py](tree_partition_dp.py), [lif_snn_experiment.py](lif_snn_experiment.py)):
   - Exact $O\bigl(n(1 + \min(n, B_0))\bigr) \subseteq O(n^2)$ prefix-automaton tree dynamic programming solver (`solve_tree_dp`) plus an alternative flag-free monochromatic relaxation DP (`solve_tree_dp_monochromatic`), executed internally in exact arbitrary-precision `int` / `fractions.Fraction` arithmetic (`eps = 0`).
   - Complete double-induction optimality proof, single-charge invariant, DFS pre-order interval / LCA bijection complexity proof, and a proof of strong NP-hardness on depth-2 DAGs alongside a 7-node non-convexity counterexample showing why Lagrangian submodular relaxation fails.
   - Bit-exact, tick-by-tick LIF SNN two-core multicast routing verification (`HandCalc-10` and `Hier-22` across 6 capacity/distribution regimes `S1`–`S6`), matching $6,688$ exhaustive small-tree brute-force tests + $17$ exact-arithmetic/scale/overflow/validation regressions (`0` mismatches).

2. **General Directed Graph Axiomatic Theory & Complexity Dichotomy** ([general_digraph_theory.md](general_digraph_theory.md), [general_digraph_solver.py](general_digraph_solver.py)):
   - **Conservation & Degeneracy Theorem**: $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$ explains why any monotone raw-edge-count objective collapses to coarsenings of weak connected components (with $\mathcal{P}_{\mathrm{SCC}}(D)$ as the directed acyclic-quotient dual), while Mancoridis et al.'s Basic $\mathrm{MQ}_{1998}$ exhibits a disconnected-component merging pathology ($K_{10}^{\leftrightarrow} \sqcup (u \to v)$: $\frac{91}{144} > \frac{23}{40}$).
   - **Symmetrization vs. Chirality**: Exact **Net-Flux Imbalance Identity** for Leicht–Newman directed modularity,
     $$Q_{\mathrm{dir}}(D, \mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P}) + \frac{1}{4 m^2} \sum_{C \in \mathcal{P}} \bigl(W(C, V \setminus C) - W(V \setminus C, C)\bigr)^2,$$
     proving $Q_{\mathrm{dir}} \equiv Q_{\mathrm{NG}}(D_{\mathrm{sym}})$ iff $D$ is strength-balanced (Eulerian), plus sharp universal bounds $-\frac{1}{2} \le Q_{\mathrm{dir}} \le 1 - \frac{1}{|\mathcal{P}|}$ and Directed CPM phase transitions / tournament collapse.
   - **Exact General-Digraph Solvers**: Exact `Fraction`-arithmetic solvers (`general_digraph_solver.py`) for Directed CPM, Leicht–Newman $Q_{\mathrm{dir}}$, Basic/Turbo MQ, Lawler $s$-$t$ max-flow terminal multicast min-cut, iterative Nice Tree-Decomposition DP on the bipartite out-star incidence graph ($\mathrm{tw}(\mathcal{I}(D)) \le 2\,\mathrm{tw}(G_{\mathrm{sym}}(D)) + 1$, including a 7-vertex series-parallel $K_4$-minor counterexample where $\mathrm{tw}(G_{\mathrm{sym}})=2$ and $\mathrm{tw}(\mathcal{I}(D))=3$), and iterative Branch-and-Bound ($1,812$ built-in exhaustive checks, `0` mismatches).

3. **Machine-Checked Lean 4.33.1 + Mathlib v4.33.1 Formalizations** (`0` `sorry`s in all proof files; standard axioms `[propext, Classical.choice, Quot.sound]` only):
   - [statements/mo-84305.lean](statements/mo-84305.lean): Faithful Basic Modularization Quality (`MQ`, extending the MO #84305 author's density comment) statement with `Computable₂` existence (`1` expected `sorry`, passing Left to Solve's `tools/lint.py`).
   - [lean_project/MO84305/MainProof.lean](lean_project/MO84305/MainProof.lean): Zero-`sorry` primitive-recursive proof of `OMA.S_mo_84305.main`, label-permutation invariance, range $[-1, 1]$, arc-reversal invariance, non-degeneracy (`17/18 > 19/36`), and the Basic MQ disconnected-merge pathology (`91/144 > 23/40`).
   - [lean_project/MO84305/StructuralTheorems.lean](lean_project/MO84305/StructuralTheorems.lean): Zero-`sorry` proofs of 20+ general-digraph structural theorems (conservation & WCC principal-filter degeneracy, CPM symmetrization, tournament collapse, Traag local cohesion-coupling optimality certificates, comparative statics, Leicht–Newman net-flux imbalance identity, and SCC acyclic-quotient refinement).
   - [proofs/mo-84305.lean](proofs/mo-84305.lean): Concise 11-line (`426`-char stripped) zero-`sorry` proof of the upstream merged weak-component `OMA.S_mo_84305.main` target (verified against `OMAStatements.S_mo_84305`, `tools/oma_guard.lean`, and `tools/lint.py`).

## Repository Layout

| File | Description |
|---|---|
| [goal.md](goal.md) | Problem specification for the 2-core rooted-tree SNN optimal partitioning task |
| [SOLUTION.md](SOLUTION.md) | Complete proofs & LIF SNN experimental report for the 2-core tree model |
| [tree_partition_dp.py](tree_partition_dp.py) | Exact `Fraction`-arithmetic tree DP, monochromatic DP, and brute-force oracle |
| [verify_exhaustive.py](verify_exhaustive.py) | Exhaustive $n \le 12$ tree cross-validation, regressions, and complexity checks |
| [lif_snn_experiment.py](lif_snn_experiment.py) | Discrete-time LIF SNN reference simulator & two-core multicast packet simulator |
| [run_all.py](run_all.py) | Unified verification runner for tree DP and SNN experiments |
| [general_digraph_theory.md](general_digraph_theory.md) | Axiomatic classification, complexity dichotomy, and exact solver proofs for general digraphs |
| [general_digraph_solver.py](general_digraph_solver.py) | Exact general-digraph solvers (CPM, $Q_{\mathrm{dir}}$, MQ, Lawler flow, Nice-TD DP, BnB) |
| [mo84305_source_analysis.md](mo84305_source_analysis.md) | Source & literature analysis of MathOverflow #84305 and degeneracy taxonomy |
| [mo84305_lean_and_proof.md](mo84305_lean_and_proof.md) | Formalization design and self-contained proofs for `statements/mo-84305.lean` |
| [statements/mo-84305.lean](statements/mo-84305.lean) | Basic MQ formalization of MO #84305 (`Credit: @mio210`) |
| [proofs/mo-84305.lean](proofs/mo-84305.lean) | 11-line (`426`-char) proof of the upstream merged `OMA.S_mo_84305.main` |
| [lean_project/](lean_project/) | Lean `v4.33.1` + Mathlib `v4.33.1` project containing `MainProof.lean` and `StructuralTheorems.lean` |

## Reproducing All Verification Suites

```bash
# 1. Tree DP exhaustive checks (6,688 instances + 17 regressions) & LIF SNN experiments
python run_all.py

# 2. General directed graph exact solvers & 1,812 exhaustive checks
python general_digraph_solver.py

# 3. Lean 4.33.1 + Mathlib v4.33.1 machine-checked compilation
cd lean_project
lake exe cache get   # first time only, downloads precompiled Mathlib .olean cache
lake build OMAStatements.S_mo_84305
lake env lean ../statements/mo-84305.lean
lake env lean ../proofs/mo-84305.lean
lake env lean MO84305/MainProof.lean
lake env lean MO84305/StructuralTheorems.lean
```
