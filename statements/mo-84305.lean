import Mathlib

/-!
# Finding optimal vertex partitioning of graphs to maximize cohesion and minimize coupling

Source: https://mathoverflow.net/questions/84305
Credit: @mio210

## The source

> Given a directed graph, find an optimal vertex partitioning to maximize the edges inside
> partitions (strong cohesion) and minimize them between partitions (loose coupling). I've yet to
> find the exact metric to optimize for but is there an algorithm that can do something like this?

In a comment (2011-12-28) the asker (reddoc) fixes what "maximize the edges" may NOT mean, and
what it should mean:

> The number of edges is definitely not a good metric because it would always lead to a trivial
> partitioning (with a single partition containing all the vertices). I think the "density" of the
> edges (= number of edges over maximal possible edges in the partition squared) may be a better
> metric.

## Reading chosen (the source leaves the metric open; we pick one canonical published reading)

* **Modeling scope (for human review).** MO 84305 explicitly leaves the optimization metric
  undecided ("I've yet to find the exact metric to optimize for"), rejecting raw edge counts in the
  comment above, suggesting per-block density `#(arcs inside C) / |C|^2`, and discussing energy
  models and correlation clustering in the answers. Selecting Basic Modularization Quality (below)
  supplies a concrete published aggregation rule and coupling penalty extending that density
  suggestion; it is *one canonical published reading* rather than a uniquely compelled transcription,
  and human review should assess this modeling choice against alternatives such as correlation
  clustering / Constant Potts Model or Leicht–Newman directed modularity.
* **Why not raw edge counts.** For every partition `P` of `V`,
  `#(arcs inside blocks) + #(arcs between blocks) = #arcs`, so maximizing the first and
  minimizing the second are the same problem, solved by the one-block partition `{V}` (or any
  coarsening of the weak components). The asker rejects this reading explicitly.
* **The metric.** "Cohesion" and "coupling" are software-engineering terms, and the asker's
  density `#(arcs inside C) / |C|^2` is the *intra-connectivity* `A_i = μ_i / N_i^2` of the
  (Basic) Modularization Quality of Mancoridis, Mitchell, Rorres, Chen, Gansner, "Using automatic
  clustering to produce high-level system organizations of source code", IWPC 1998
  (the objective of the Bunch module-dependency clustering tool):
  - `A_i = μ_i / N_i^2` (`μ_i` = arcs with both ends in cluster `i`, `N_i` = size of cluster `i`);
  - `E_ij = ε_ij / (2 N_i N_j)` for `i ≠ j` (`ε_ij` = arcs between clusters `i` and `j`,
    in either direction; the paper sets `E_ii = 0` on the diagonal);
  - `MQ = (1/k) Σ_i A_i - (1 / (k(k-1)/2)) Σ_{i<j} E_ij` if `k > 1`, and `MQ = A_1` if `k = 1`,
    where `k` is the number of (non-empty) clusters. Then `-1 ≤ MQ ≤ 1`.
  The denominator `N_i^2` counts loops, so digraphs here may have loops (as Mathlib's `Digraph`).
* **"Is there an algorithm"** is formalized literally: there is a *computable* map
  (`Computable₂`, Mathlib's notion of a partial-recursive/Turing-computable total function)
  sending every finite digraph to a partition of its vertices of maximum `MQ`.
  A finite digraph on `Fin n` is encoded by `n` and a list of arcs `E : List (ℕ × ℕ)`
  (pairs with an entry `≥ n` are ignored; every digraph on `Fin n` arises this way);
  a partition of `Fin n` is encoded by a labelling `c : Fin n → ℕ` (the blocks are the non-empty
  fibres; every partition arises this way). The algorithm outputs a list of labels `l : List ℕ`
  decoded via `ofLabels n l = fun i => l.getD i 0` (the output list need not have length `n`:
  indices `≥ l.length` default to label `0`, so `[]` decodes to the all-`0` partition, and entries
  at indices `≥ n` are ignored).
  No efficiency requirement is stated in the source, so none is imposed here.

## Remarks for the reviewer

* Read literally, the question has the affirmative answer "exhaustive search": `main` is true, and
  it is non-vacuous only through `Computable₂` (without it `∃ alg` would follow from choice).
  A polynomial-time requirement is NOT in the source and is not added (it would be a
  strengthening; Mathlib also has no P/NP). Related objectives are NP-hard (Newman modularity:
  Brandes et al. 2008; correlation clustering: Bansal–Blum–Chawla 2004), as the MO answer by
  Musick says ("many variants of this problem are NP-hard").
* Arcs are counted as vertex pairs `(u, v) : Fin n × Fin n` with `(u, v) ∈ E`, so duplicate entries
  of `E` count once and entries with a coordinate `≥ n` are ignored; hence `μ_i ≤ N_i ^ 2` and
  `ε_ij ≤ 2 N_i N_j`. `k` is the number of labels actually used, so empty clusters never enter.
  `MQ` depends only on the partition (the fibres of `c`), not on the label values. For `n = 0`,
  `clusters c` is empty (`k = 0`) and totalized rational division `x / 0 = 0` gives `MQ = 0`.
* The paper displays the coupling sum as `Σ_{i,j} E_ij`; it is read over unordered pairs
  `i < j` (with `ε_ij` counting both directions), matching both the paper's worked 3-cluster
  example (which sums 3 inter-cluster terms) and its stated bound `-1 ≤ MQ ≤ 1`.
* Basic MQ is stated as published, without repairs. Its `(1/k)`-averaging of the `A_i` can favour
  merging weakly disconnected parts (e.g. bidirected `K₁₀` plus a disjoint arc: `{V}` scores
  `91/144`, the two components `23/40`). This is a property of Basic MQ (Mancoridis et al.'s
  aggregation of the asker's density), not of the translation.
* This differs on purpose from the raw-edge-count reading (`max #inside`, `min #between`), whose
  optimum is `{V}` (or any coarsening of the weak components) because
  `#inside + #between = #arcs`. The asker rejects that reading in the comment quoted above.
-/

namespace OMA.S_mo_84305

open Finset

/-- The finite digraph (loops allowed) on `Fin n` whose arcs are the pairs in `E`. -/
def toDigraph (n : ℕ) (E : List (ℕ × ℕ)) : Digraph (Fin n) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ E

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (toDigraph n E).Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ E))

/-- The clusters of the labelling `c`: the labels actually used. -/
def clusters {n : ℕ} (c : Fin n → ℕ) : Finset ℕ := univ.image c

/-- `N_a`: the number of vertices in cluster `a`. -/
def clusterSize {n : ℕ} (c : Fin n → ℕ) (a : ℕ) : ℕ := #{v | c v = a}

/-- The number of arcs from cluster `a` to cluster `b` (`μ_a` when `a = b`). -/
def arcsFromTo (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ) (a b : ℕ) : ℕ :=
  #{p : Fin n × Fin n | (toDigraph n E).Adj p.1 p.2 ∧ c p.1 = a ∧ c p.2 = b}

/-- Intra-connectivity (cohesion, the asker's density) `A_a = μ_a / N_a ^ 2`. -/
def intraConnectivity (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ) (a : ℕ) : ℚ :=
  (arcsFromTo n E c a a : ℚ) / (clusterSize c a : ℚ) ^ 2

/-- Inter-connectivity (coupling) `E_ab = ε_ab / (2 N_a N_b)` for distinct clusters `a ≠ b`,
where `ε_ab` counts arcs between `a` and `b` in either direction (`MQ` only evaluates this
on `a < b`; the paper sets `E_aa = 0` on the diagonal). -/
def interConnectivity (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ) (a b : ℕ) : ℚ :=
  ((arcsFromTo n E c a b : ℚ) + (arcsFromTo n E c b a : ℚ)) /
    (2 * (clusterSize c a : ℚ) * (clusterSize c b : ℚ))

/-- Basic Modularization Quality (Mancoridis et al. 1998) of the partition given by `c`. -/
def MQ (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ) : ℚ :=
  let k : ℚ := ((clusters c).card : ℚ)
  if (clusters c).card = 1 then
    -- `k = 1`: `MQ = A_1` (the sum has exactly one term)
    (∑ a ∈ clusters c, intraConnectivity n E c a)
  else
    -- `k ≥ 2` (for `n = 0` there are no clusters and every term is `0`)
    (1 / k) * (∑ a ∈ clusters c, intraConnectivity n E c a) -
      (1 / (k * (k - 1) / 2)) *
        (∑ a ∈ clusters c, ∑ b ∈ (clusters c).filter (a < ·), interConnectivity n E c a b)

/-- The partition encoded by an output list of labels: vertex `i` gets label `l[i]`
(default `0` if `i ≥ l.length`, so `[]` decodes to the all-`0` partition; entries at indices
`≥ n` are ignored). -/
def ofLabels (n : ℕ) (l : List ℕ) : Fin n → ℕ := fun i => l.getD i 0

/-- **MO 84305.** There is an algorithm which, given a finite directed graph, finds a vertex
partition maximizing cohesion minus coupling, measured by the (Basic) Modularization Quality,
whose cohesion term is the asker's per-block edge density `#arcs inside / |block| ^ 2`. -/
theorem main :
    ∃ alg : ℕ → List (ℕ × ℕ) → List ℕ, Computable₂ alg ∧
      ∀ (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ),
        MQ n E c ≤ MQ n E (ofLabels n (alg n E)) := by
  sorry

end OMA.S_mo_84305
