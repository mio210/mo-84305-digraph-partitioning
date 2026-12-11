import Mathlib

/-!
# MO 84305 — machine-checked proof of `main`

This file repeats, verbatim, the definitions of `statements/mo-84305.lean` (namespace
`OMA.S_mo_84305`) and proves its `theorem main` with no `sorry`:

* an explicit brute-force algorithm `bruteForce` is primitive recursive (hence `Computable₂`), and
* its output maximizes the Basic Modularization Quality `MQ` over all partitions.

It also proves full label-permutation invariance (`MQ_fibre_invariant`), the range bound
`-1 ≤ MQ ≤ 1` (`MQ_mem_Icc`), global arc-reversal invariance (`MQ_arc_reversal`), non-degeneracy
on two loopy `K₃` clusters joined by a bridge arc (`twoLoopyK3Bridge`: `17/18 > 19/36`), and the
disconnected-merge pathology of Basic MQ (`pathology`: bidirected `K₁₀` plus a disjoint arc,
`{V}` scores `91/144 > 23/40`).

Proof outline.
1. `MQ` only depends on the fibres of the labelling and on the order of the labels
   (`MQ_congr`); every labelling `c` has an order-isomorphic relabelling `rankLabel c` with
   values `< n`, so it suffices to search the lists in `allLists n n` (length `n`, entries `< n`).
2. For such a list `l`, `MQ · (n!)⁴ = Xs - Ys` with natural numbers `Xs`, `Ys` given by
   bounded sums (`MQ_mul_DD`), so comparing two candidates is a comparison of naturals
   (`MQ_le_iff`).
3. `bruteForce` is a left fold of an arg-max step over `allLists n n`; every ingredient is
   built from `Primrec` combinators of Mathlib.
-/

namespace OMA.S_mo_84305

open Finset

/-! ## The definitions of `statements/mo-84305.lean` (verbatim) -/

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

/-! ## Basic facts -/

section Basic

variable {n : ℕ}

lemma mem_clusters {c : Fin n → ℕ} {a : ℕ} : a ∈ clusters c ↔ ∃ v, c v = a := by
  simp [clusters]

lemma clusterSize_pos_iff {c : Fin n → ℕ} {a : ℕ} : 0 < clusterSize c a ↔ a ∈ clusters c := by
  simp [clusterSize, clusters, Finset.card_pos, Finset.filter_nonempty_iff]

lemma card_clusters_le (c : Fin n → ℕ) : (clusters c).card ≤ n :=
  Finset.card_image_le.trans (by simp)

lemma clusterSize_le (c : Fin n → ℕ) (a : ℕ) : clusterSize c a ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma arcsFromTo_le (E : List (ℕ × ℕ)) (c : Fin n → ℕ) (a b : ℕ) :
    arcsFromTo n E c a b ≤ clusterSize c a * clusterSize c b := by
  unfold arcsFromTo clusterSize
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
  exact ⟨hp.2.1, hp.2.2⟩

end Basic

/-! ## Step 1: `MQ` depends only on the fibres and the order of the labels -/

section Invariance

variable {n : ℕ} (E : List (ℕ × ℕ)) {c d : Fin n → ℕ}

/-- Transport of a label of `c` to the corresponding label of `d`. -/
noncomputable def transfer (c d : Fin n → ℕ) (a : ℕ) : ℕ :=
  if h : ∃ v, c v = a then d h.choose else 0

lemma transfer_apply (h : ∀ u v, c u = c v ↔ d u = d v) (u : Fin n) :
    transfer c d (c u) = d u := by
  have hex : ∃ v, c v = c u := ⟨u, rfl⟩
  rw [transfer, dif_pos hex]
  exact (h _ u).1 hex.choose_spec

lemma sum_clusters_congr {M : Type*} [AddCommMonoid M] (h : ∀ u v, c u = c v ↔ d u = d v)
    (f g : ℕ → M) (hfg : ∀ u, f (c u) = g (d u)) :
    ∑ a ∈ clusters c, f a = ∑ b ∈ clusters d, g b := by
  have h' : ∀ u v, d u = d v ↔ c u = c v := fun u v => (h u v).symm
  refine Finset.sum_nbij' (transfer c d) (transfer d c) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨u, rfl⟩ := mem_clusters.1 ha
    rw [transfer_apply h]
    exact mem_clusters.2 ⟨u, rfl⟩
  · intro b hb
    obtain ⟨u, rfl⟩ := mem_clusters.1 hb
    rw [transfer_apply h']
    exact mem_clusters.2 ⟨u, rfl⟩
  · intro a ha
    obtain ⟨u, rfl⟩ := mem_clusters.1 ha
    rw [transfer_apply h, transfer_apply h']
  · intro b hb
    obtain ⟨u, rfl⟩ := mem_clusters.1 hb
    rw [transfer_apply h', transfer_apply h]
  · intro a ha
    obtain ⟨u, rfl⟩ := mem_clusters.1 ha
    rw [transfer_apply h]
    exact hfg u

lemma clusterSize_congr (h : ∀ u v, c u = c v ↔ d u = d v) (u : Fin n) :
    clusterSize c (c u) = clusterSize d (d u) := by
  unfold clusterSize
  rw [Finset.filter_congr (q := fun v => d v = d u) (fun v _ => h v u)]

lemma arcsFromTo_congr (h : ∀ u v, c u = c v ↔ d u = d v) (u w : Fin n) :
    arcsFromTo n E c (c u) (c w) = arcsFromTo n E d (d u) (d w) := by
  unfold arcsFromTo
  rw [Finset.filter_congr
    (q := fun p : Fin n × Fin n => (toDigraph n E).Adj p.1 p.2 ∧ d p.1 = d u ∧ d p.2 = d w)
    (fun p _ => by rw [h p.1 u, h p.2 w])]

lemma intra_congr (h : ∀ u v, c u = c v ↔ d u = d v) (u : Fin n) :
    intraConnectivity n E c (c u) = intraConnectivity n E d (d u) := by
  simp only [intraConnectivity, arcsFromTo_congr E h u u, clusterSize_congr h u]

lemma inter_congr (h : ∀ u v, c u = c v ↔ d u = d v) (u w : Fin n) :
    interConnectivity n E c (c u) (c w) = interConnectivity n E d (d u) (d w) := by
  simp only [interConnectivity, arcsFromTo_congr E h u w, arcsFromTo_congr E h w u,
    clusterSize_congr h u, clusterSize_congr h w]

theorem MQ_congr (h : ∀ u v, c u = c v ↔ d u = d v) (hlt : ∀ u v, c u < c v ↔ d u < d v) :
    MQ n E c = MQ n E d := by
  have hk : (clusters c).card = (clusters d).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact sum_clusters_congr h _ _ (fun _ => rfl)
  have hA : ∑ a ∈ clusters c, intraConnectivity n E c a =
      ∑ a ∈ clusters d, intraConnectivity n E d a :=
    sum_clusters_congr h _ _ (intra_congr E h)
  have hE : ∑ a ∈ clusters c, ∑ b ∈ (clusters c).filter (a < ·), interConnectivity n E c a b =
      ∑ a ∈ clusters d, ∑ b ∈ (clusters d).filter (a < ·), interConnectivity n E d a b := by
    refine sum_clusters_congr h _ _ (fun u => ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_clusters_congr h _ _ (fun w => ?_)
    rw [inter_congr E h u w]
    simp only [hlt u w]
  simp only [MQ, hk, hA, hE]

lemma inter_symm (e : Fin n → ℕ) (a b : ℕ) :
    interConnectivity n E e a b = interConnectivity n E e b a := by
  unfold interConnectivity
  ring

lemma two_mul_sum_inter (e : Fin n → ℕ) :
    2 * (∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (a < ·), interConnectivity n E e a b) =
      ∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (a ≠ ·), interConnectivity n E e a b := by
  have hswap : ∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (· < a), interConnectivity n E e a b =
      ∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (a < ·), interConnectivity n E e a b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [inter_symm E e b a]
  calc 2 * (∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (a < ·), interConnectivity n E e a b)
      = ∑ a ∈ clusters e, ((∑ b ∈ (clusters e).filter (a < ·), interConnectivity n E e a b) +
          (∑ b ∈ (clusters e).filter (· < a), interConnectivity n E e a b)) := by
        rw [Finset.sum_add_distrib, hswap]
        ring
    _ = ∑ a ∈ clusters e, ∑ b ∈ (clusters e).filter (a ≠ ·), interConnectivity n E e a b := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · simp [hlt, hlt.ne, not_lt.2 hlt.le]
        · simp
        · simp [hgt, hgt.ne', not_lt.2 hgt.le]

/-- Full label invariance: `MQ` depends only on the fibre partition induced by `c`
(even under order-reversing relabellings). -/
theorem MQ_fibre_invariant (h : ∀ u v, c u = c v ↔ d u = d v) :
    MQ n E c = MQ n E d := by
  have hk : (clusters c).card = (clusters d).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact sum_clusters_congr h _ _ (fun _ => rfl)
  have hA : ∑ a ∈ clusters c, intraConnectivity n E c a =
      ∑ a ∈ clusters d, intraConnectivity n E d a :=
    sum_clusters_congr h _ _ (intra_congr E h)
  have hE2 : 2 * (∑ a ∈ clusters c, ∑ b ∈ (clusters c).filter (a < ·), interConnectivity n E c a b) =
      2 * (∑ a ∈ clusters d, ∑ b ∈ (clusters d).filter (a < ·), interConnectivity n E d a b) := by
    rw [two_mul_sum_inter E c, two_mul_sum_inter E d]
    refine sum_clusters_congr h _ _ (fun u => ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_clusters_congr h _ _ (fun w => ?_)
    rw [inter_congr E h u w]
    simp only [ne_eq, h u w]
  have hE : ∑ a ∈ clusters c, ∑ b ∈ (clusters c).filter (a < ·), interConnectivity n E c a b =
      ∑ a ∈ clusters d, ∑ b ∈ (clusters d).filter (a < ·), interConnectivity n E d a b := by
    linarith
  simp only [MQ, hk, hA, hE]

/-- The rank of the label of `v` among the used labels. -/
def rankLabel (c : Fin n → ℕ) (v : Fin n) : ℕ := #{a ∈ clusters c | a < c v}

lemma rankLabel_lt_of_lt {u v : Fin n} (h : c u < c v) : rankLabel c u < rankLabel c v := by
  unfold rankLabel
  apply Finset.card_lt_card
  have hsub : {a ∈ clusters c | a < c u} ⊆ {a ∈ clusters c | a < c v} := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.trans h⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨c u, ?_, ?_⟩
  · simp only [Finset.mem_filter]
    exact ⟨mem_clusters.2 ⟨u, rfl⟩, h⟩
  · simp

lemma rankLabel_iff (c : Fin n → ℕ) (u v : Fin n) :
    (c u = c v ↔ rankLabel c u = rankLabel c v) ∧
      (c u < c v ↔ rankLabel c u < rankLabel c v) := by
  rcases lt_trichotomy (c u) (c v) with h | h | h
  · have := rankLabel_lt_of_lt h
    exact ⟨⟨fun h' => by omega, fun h' => by omega⟩, ⟨fun _ => this, fun _ => h⟩⟩
  · have : rankLabel c u = rankLabel c v := by simp only [rankLabel, h]
    exact ⟨⟨fun _ => this, fun _ => h⟩, ⟨fun h' => by omega, fun h' => by omega⟩⟩
  · have := rankLabel_lt_of_lt h
    exact ⟨⟨fun h' => by omega, fun h' => by omega⟩, ⟨fun h' => by omega, fun h' => by omega⟩⟩

lemma rankLabel_lt (c : Fin n → ℕ) (v : Fin n) : rankLabel c v < n := by
  unfold rankLabel
  refine lt_of_lt_of_le (Finset.card_lt_card ?_) (card_clusters_le c)
  rw [Finset.filter_ssubset]
  exact ⟨c v, mem_clusters.2 ⟨v, rfl⟩, lt_irrefl _⟩

end Invariance

/-! ## Step 2: candidates and an exact natural-number score -/

section Score

/-- All lists of length `j` with entries `< n`. -/
def allLists (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | j + 1 => (allLists n j).flatMap (fun l => (List.range n).map (fun a => a :: l))

lemma mem_allLists {n : ℕ} : ∀ {j : ℕ} {l : List ℕ}, l ∈ allLists n j ↔ l.length = j ∧ ∀ x ∈ l, x < n
  | 0, l => by cases l <;> simp [allLists]
  | j + 1, [] => by simp [allLists]
  | j + 1, a :: l => by
      rw [allLists, List.mem_flatMap]
      constructor
      · rintro ⟨l', hl', hmem⟩
        rw [List.mem_map] at hmem
        obtain ⟨a', ha', heq⟩ := hmem
        simp only [List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨h1, h2⟩ := mem_allLists.1 hl'
        refine ⟨by simp [h1], ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_range.1 ha'
        · exact h2 x hx
      · rintro ⟨hlen, hall⟩
        refine ⟨l, mem_allLists.2 ⟨by simpa using hlen, fun x hx => hall x (by simp [hx])⟩, ?_⟩
        exact List.mem_map.2 ⟨a, List.mem_range.2 (hall a (by simp)), rfl⟩

/-- A list whose first `n` entries (read with default `0`) are `< n`. -/
def Valid (n : ℕ) (l : List ℕ) : Prop := ∀ i < n, l.getD i 0 < n

lemma valid_of_mem {n : ℕ} {l : List ℕ} (h : l ∈ allLists n n) : Valid n l := by
  obtain ⟨hlen, hall⟩ := mem_allLists.1 h
  intro i hi
  rw [List.getD_eq_getElem l 0 (by omega)]
  exact hall _ (by simp)

lemma valid_nil (n : ℕ) : Valid n [] := by
  intro i hi
  simp only [List.getD_nil]
  omega

/-- `N_a` computed from a list of labels. -/
def cnt (n : ℕ) (l : List ℕ) (a : ℕ) : ℕ := ∑ i ∈ range n, if l.getD i 0 = a then 1 else 0

/-- Arcs from cluster `a` to cluster `b`, computed from a list of labels. -/
def arc (n : ℕ) (E : List (ℕ × ℕ)) (l : List ℕ) (a b : ℕ) : ℕ :=
  ∑ u ∈ range n, ∑ v ∈ range n, if (u, v) ∈ E ∧ l.getD u 0 = a ∧ l.getD v 0 = b then 1 else 0

/-- Number of clusters, computed from a list of labels with entries `< n`. -/
def kk (n : ℕ) (l : List ℕ) : ℕ := ∑ a ∈ range n, if 0 < cnt n l a then 1 else 0

/-- A common denominator: `(n!)⁴`. -/
def DD (n : ℕ) : ℕ := n.factorial * n.factorial * n.factorial * n.factorial

/-- `MQ · (n!)⁴ = Xs - Ys`: the cohesion part. -/
def Xs (n : ℕ) (E : List (ℕ × ℕ)) (l : List ℕ) : ℕ :=
  ∑ a ∈ range n, if 0 < cnt n l a then
    arc n E l a a * (DD n / (kk n l * (cnt n l a * cnt n l a))) else 0

/-- `MQ · (n!)⁴ = Xs - Ys`: the coupling part. -/
def Ys (n : ℕ) (E : List (ℕ × ℕ)) (l : List ℕ) : ℕ :=
  ∑ a ∈ range n, if 0 < cnt n l a then
    ∑ b ∈ range n, (if 0 < cnt n l b then
      (if a < b then (arc n E l a b + arc n E l b a) *
        (DD n / (kk n l * (kk n l - 1) * cnt n l a * cnt n l b)) else 0) else 0)
  else 0

variable {n : ℕ}

lemma clusterSize_ofLabels (l : List ℕ) (a : ℕ) : clusterSize (ofLabels n l) a = cnt n l a := by
  rw [clusterSize, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if l.getD i 0 = a then 1 else 0) n

lemma arcsFromTo_ofLabels (E : List (ℕ × ℕ)) (l : List ℕ) (a b : ℕ) :
    arcsFromTo n E (ofLabels n l) a b = arc n E l a b := by
  rw [arcsFromTo, Finset.card_filter, Fintype.sum_prod_type]
  unfold arc
  rw [← Fin.sum_univ_eq_sum_range (fun u => ∑ v ∈ range n,
    if (u, v) ∈ E ∧ l.getD u 0 = a ∧ l.getD v 0 = b then 1 else 0) n]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range (fun v =>
    if ((u : ℕ), v) ∈ E ∧ l.getD u 0 = a ∧ l.getD v 0 = b then 1 else 0) n]
  rfl

lemma clusters_ofLabels {l : List ℕ} (hl : Valid n l) :
    clusters (ofLabels n l) = (range n).filter (fun a => 0 < cnt n l a) := by
  ext a
  rw [Finset.mem_filter, Finset.mem_range, ← clusterSize_ofLabels, clusterSize_pos_iff]
  constructor
  · intro ha
    refine ⟨?_, ha⟩
    obtain ⟨v, rfl⟩ := mem_clusters.1 ha
    exact hl v v.isLt
  · exact fun h => h.2

lemma card_clusters_ofLabels {l : List ℕ} (hl : Valid n l) :
    (clusters (ofLabels n l)).card = kk n l := by
  rw [clusters_ofLabels hl, Finset.card_filter]
  rfl

lemma sum_clusters_ofLabels {M : Type*} [AddCommMonoid M] {l : List ℕ} (hl : Valid n l)
    (f : ℕ → M) :
    ∑ a ∈ clusters (ofLabels n l), f a = ∑ a ∈ range n, if 0 < cnt n l a then f a else 0 := by
  rw [clusters_ofLabels hl, Finset.sum_filter]

/-- `MQ` without the `k = 1` case split (for `k = 1` the coupling coefficient is `1/0 = 0`). -/
lemma MQ_eq (E : List (ℕ × ℕ)) (c : Fin n → ℕ) : MQ n E c =
    (1 / ((clusters c).card : ℚ)) * (∑ a ∈ clusters c, intraConnectivity n E c a) -
      (1 / (((clusters c).card : ℚ) * (((clusters c).card : ℚ) - 1) / 2)) *
        (∑ a ∈ clusters c, ∑ b ∈ (clusters c).filter (a < ·), interConnectivity n E c a b) := by
  simp only [MQ]
  split_ifs with h
  · rw [h]
    simp
  · rfl

lemma termX {k N μ D : ℕ} (hk : 0 < k) (hN : 0 < N) (hdvd : k * (N * N) ∣ D) :
    1 / (k : ℚ) * ((μ : ℚ) / (N : ℚ) ^ 2) * (D : ℚ) = ((μ * (D / (k * (N * N))) : ℕ) : ℚ) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_mul, Nat.cast_div hdvd
    (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.mul_pos hk (Nat.mul_pos hN hN))))]
  push_cast
  field_simp

lemma termY {k Na Nb x y D : ℕ} (hk : 1 < k) (ha : 0 < Na) (hb : 0 < Nb)
    (hdvd : k * (k - 1) * Na * Nb ∣ D) :
    1 / ((k : ℚ) * ((k : ℚ) - 1) / 2) * (((x : ℚ) + (y : ℚ)) / (2 * (Na : ℚ) * (Nb : ℚ))) *
        (D : ℚ) = (((x + y) * (D / (k * (k - 1) * Na * Nb)) : ℕ) : ℚ) := by
  have hk1 : 0 < k - 1 := by omega
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1' : (k : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < k := by exact_mod_cast hk
    exact sub_ne_zero.2 (ne_of_gt this)
  have ha' : (Na : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (Nb : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Nat.cast_mul, Nat.cast_div hdvd (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hk1) ha) hb)))]
  push_cast [Nat.cast_sub hk.le]
  field_simp

lemma dvd_DD_X {k N : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hN : 0 < N) (hNn : N ≤ n) :
    k * (N * N) ∣ DD n := by
  have h1 : k * (N * N) ∣ n.factorial * (n.factorial * n.factorial) :=
    mul_dvd_mul (Nat.dvd_factorial hk hkn)
      (mul_dvd_mul (Nat.dvd_factorial hN hNn) (Nat.dvd_factorial hN hNn))
  exact h1.trans ⟨n.factorial, by unfold DD; ring⟩

lemma dvd_DD_Y {k Na Nb : ℕ} (hk : 1 < k) (hkn : k ≤ n) (ha : 0 < Na) (han : Na ≤ n)
    (hb : 0 < Nb) (hbn : Nb ≤ n) : k * (k - 1) * Na * Nb ∣ DD n :=
  mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (Nat.dvd_factorial (by omega) hkn)
    (Nat.dvd_factorial (by omega) (by omega))) (Nat.dvd_factorial ha han))
    (Nat.dvd_factorial hb hbn)

lemma Xs_eq (E : List (ℕ × ℕ)) {l : List ℕ} (hl : Valid n l) :
    Xs n E l = ∑ a ∈ clusters (ofLabels n l), arcsFromTo n E (ofLabels n l) a a *
      (DD n / ((clusters (ofLabels n l)).card *
        (clusterSize (ofLabels n l) a * clusterSize (ofLabels n l) a))) := by
  rw [sum_clusters_ofLabels hl]
  simp only [clusterSize_ofLabels, arcsFromTo_ofLabels, card_clusters_ofLabels hl]
  rfl

lemma Ys_eq (E : List (ℕ × ℕ)) {l : List ℕ} (hl : Valid n l) :
    Ys n E l = ∑ a ∈ clusters (ofLabels n l), ∑ b ∈ (clusters (ofLabels n l)).filter (a < ·),
      (arcsFromTo n E (ofLabels n l) a b + arcsFromTo n E (ofLabels n l) b a) *
        (DD n / ((clusters (ofLabels n l)).card * ((clusters (ofLabels n l)).card - 1) *
          clusterSize (ofLabels n l) a * clusterSize (ofLabels n l) b)) := by
  rw [sum_clusters_ofLabels hl]
  unfold Ys
  refine Finset.sum_congr rfl (fun a _ => ?_)
  split_ifs with ha
  · rw [Finset.sum_filter, sum_clusters_ofLabels hl]
    simp only [clusterSize_ofLabels, arcsFromTo_ofLabels, card_clusters_ofLabels hl]
  · rfl

theorem MQ_mul_DD (E : List (ℕ × ℕ)) {l : List ℕ} (hl : Valid n l) :
    MQ n E (ofLabels n l) * (DD n : ℚ) = (Xs n E l : ℚ) - (Ys n E l : ℚ) := by
  rw [MQ_eq, sub_mul]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_mul, Xs_eq E hl, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hN := clusterSize_pos_iff.2 ha
    have hk : 0 < (clusters (ofLabels n l)).card := Finset.card_pos.2 ⟨a, ha⟩
    exact termX hk hN (dvd_DD_X hk (card_clusters_le _) hN (clusterSize_le _ _))
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Ys_eq E hl, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.mem_filter] at hb
    have hNa := clusterSize_pos_iff.2 ha
    have hNb := clusterSize_pos_iff.2 hb.1
    have hk : 1 < (clusters (ofLabels n l)).card :=
      Finset.one_lt_card.2 ⟨a, ha, b, hb.1, ne_of_lt hb.2⟩
    exact termY hk hNa hNb (dvd_DD_Y hk (card_clusters_le _) hNa (clusterSize_le _ _) hNb
      (clusterSize_le _ _))

theorem MQ_le_iff (E : List (ℕ × ℕ)) {l₁ l₂ : List ℕ} (h₁ : Valid n l₁) (h₂ : Valid n l₂) :
    MQ n E (ofLabels n l₁) ≤ MQ n E (ofLabels n l₂) ↔
      Xs n E l₁ + Ys n E l₂ ≤ Xs n E l₂ + Ys n E l₁ := by
  have hD : (0 : ℚ) < DD n := by
    unfold DD
    have := Nat.factorial_pos n
    positivity
  rw [← mul_le_mul_iff_of_pos_right hD, MQ_mul_DD E h₁, MQ_mul_DD E h₂, sub_le_sub_iff]
  norm_cast

end Score

/-! ## Step 3: the algorithm and its correctness -/

section Algorithm

/-- One arg-max step: keep `best` unless `l` has strictly larger `MQ`. -/
def step (n : ℕ) (E : List (ℕ × ℕ)) (best l : List ℕ) : List ℕ :=
  if Xs n E best + Ys n E l < Xs n E l + Ys n E best then l else best

/-- Exhaustive search over all labellings with labels `< n`. -/
def bruteForce (n : ℕ) (E : List (ℕ × ℕ)) : List ℕ := (allLists n n).foldl (step n E) []

lemma foldl_step_spec {n : ℕ} (E : List (ℕ × ℕ)) :
    ∀ (L : List (List ℕ)) (acc : List ℕ), Valid n acc → (∀ x ∈ L, Valid n x) →
      Valid n (L.foldl (step n E) acc) ∧
        MQ n E (ofLabels n acc) ≤ MQ n E (ofLabels n (L.foldl (step n E) acc)) ∧
        ∀ x ∈ L, MQ n E (ofLabels n x) ≤ MQ n E (ofLabels n (L.foldl (step n E) acc))
  | [], acc, hacc, _ => ⟨hacc, le_rfl, by simp⟩
  | x :: L, acc, hacc, hL => by
    have hx : Valid n x := hL x (by simp)
    have hL' : ∀ y ∈ L, Valid n y := fun y hy => hL y (by simp [hy])
    have hstep : Valid n (step n E acc x) ∧
        MQ n E (ofLabels n acc) ≤ MQ n E (ofLabels n (step n E acc x)) ∧
        MQ n E (ofLabels n x) ≤ MQ n E (ofLabels n (step n E acc x)) := by
      unfold step
      split_ifs with h
      · exact ⟨hx, (MQ_le_iff E hacc hx).2 h.le, le_rfl⟩
      · exact ⟨hacc, le_rfl, (MQ_le_iff E hx hacc).2 (by omega)⟩
    obtain ⟨h1, h2, h3⟩ := foldl_step_spec E L (step n E acc x) hstep.1 hL'
    rw [List.foldl_cons]
    refine ⟨h1, hstep.2.1.trans h2, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hstep.2.2.trans h2
    · exact h3 y hy

theorem bruteForce_optimal (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ) :
    MQ n E c ≤ MQ n E (ofLabels n (bruteForce n E)) := by
  let l : List ℕ := (List.range n).map (fun i => if h : i < n then rankLabel c ⟨i, h⟩ else 0)
  have hlen : l.length = n := by simp [l]
  have hofl : ofLabels n l = rankLabel c := by
    funext i
    simp only [ofLabels]
    rw [List.getD_eq_getElem l 0 (by simp [hlen])]
    simp [l]
  have hmem : l ∈ allLists n n := by
    refine mem_allLists.2 ⟨hlen, ?_⟩
    intro x hx
    simp only [l, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [dif_pos hi]
    exact rankLabel_lt c _
  have hc : MQ n E c = MQ n E (ofLabels n l) := by
    rw [hofl]
    exact MQ_congr E (fun u v => (rankLabel_iff c u v).1) (fun u v => (rankLabel_iff c u v).2)
  rw [hc]
  exact (foldl_step_spec E (allLists n n) [] (valid_nil n)
    (fun x hx => valid_of_mem hx)).2.2 l hmem

end Algorithm

/-! ## Step 4: `bruteForce` is primitive recursive -/

section Computability

lemma sum_range_eq_list_sum (f : ℕ → ℕ) : ∀ m, ∑ i ∈ range m, f i = ((List.range m).map f).sum
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      sum_range_eq_list_sum f m]
    simp

lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun l => by dsimp; induction l <;> simp [*])

lemma primrec_sum_range {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {m : α → ℕ}
    (hf : Primrec₂ f) (hm : Primrec m) : Primrec fun x => ∑ i ∈ range (m x), f x i :=
  (primrec_list_sum.comp (Primrec.list_map (Primrec.list_range.comp hm) hf)).of_eq
    (fun x => (sum_range_eq_list_sum (f x) (m x)).symm)

lemma primrec_mem : PrimrecRel (fun (L : List (ℕ × ℕ)) (y : ℕ × ℕ) => y ∈ L) :=
  (PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (@Eq (ℕ × ℕ)))).of_eq
    (fun L y => by simp)

variable {α : Type*} [Primcodable α]

lemma primrec_cnt {n : α → ℕ} {l : α → List ℕ} {a : α → ℕ}
    (hn : Primrec n) (hl : Primrec l) (ha : Primrec a) :
    Primrec fun x => cnt (n x) (l x) (a x) := by
  unfold cnt
  refine primrec_sum_range (f := fun x i => if (l x).getD i 0 = a x then 1 else 0) ?_ hn
  exact Primrec.ite (Primrec.eq.comp ((Primrec.list_getD 0).comp (hl.comp Primrec.fst)
    Primrec.snd) (ha.comp Primrec.fst)) (Primrec.const 1) (Primrec.const 0)

lemma primrec_arc {n : α → ℕ} {E : α → List (ℕ × ℕ)} {l : α → List ℕ} {a b : α → ℕ}
    (hn : Primrec n) (hE : Primrec E) (hl : Primrec l) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => arc (n x) (E x) (l x) (a x) (b x) := by
  unfold arc
  refine primrec_sum_range (f := fun x u => ∑ v ∈ range (n x),
    if (u, v) ∈ E x ∧ (l x).getD u 0 = a x ∧ (l x).getD v 0 = b x then 1 else 0) ?_ hn
  refine primrec_sum_range (α := α × ℕ) (f := fun p v =>
    if (p.2, v) ∈ E p.1 ∧ (l p.1).getD p.2 0 = a p.1 ∧ (l p.1).getD v 0 = b p.1 then 1 else 0)
    ?_ (hn.comp Primrec.fst)
  refine Primrec.ite ?_ (Primrec.const 1) (Primrec.const 0)
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)
  · exact primrec_mem.comp (hE.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  · exact Primrec.eq.comp ((Primrec.list_getD 0).comp (hl.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) (ha.comp (Primrec.fst.comp Primrec.fst))
  · exact Primrec.eq.comp ((Primrec.list_getD 0).comp (hl.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd) (hb.comp (Primrec.fst.comp Primrec.fst))

lemma primrec_kk {n : α → ℕ} {l : α → List ℕ} (hn : Primrec n) (hl : Primrec l) :
    Primrec fun x => kk (n x) (l x) := by
  unfold kk
  refine primrec_sum_range (f := fun x a => if 0 < cnt (n x) (l x) a then 1 else 0) ?_ hn
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0)
    (primrec_cnt (hn.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd))
    (Primrec.const 1) (Primrec.const 0)

lemma primrec_factorial : Primrec Nat.factorial := by
  have h := Primrec.nat_rec (f := fun _ : Unit => (1 : ℕ))
    (g := fun _ (p : ℕ × ℕ) => (p.1 + 1) * p.2) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (h.comp (Primrec.const ()) Primrec.id).of_eq (fun m => ?_)
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.factorial_succ, ← ih]; rfl

lemma primrec_DD {n : α → ℕ} (hn : Primrec n) : Primrec fun x => DD (n x) := by
  unfold DD
  have hf := primrec_factorial.comp hn
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hf hf) hf) hf

lemma primrec_Xs {n : α → ℕ} {E : α → List (ℕ × ℕ)} {l : α → List ℕ}
    (hn : Primrec n) (hE : Primrec E) (hl : Primrec l) :
    Primrec fun x => Xs (n x) (E x) (l x) := by
  unfold Xs
  refine primrec_sum_range (f := fun x a => if 0 < cnt (n x) (l x) a then
    arc (n x) (E x) (l x) a a * (DD (n x) / (kk (n x) (l x) * (cnt (n x) (l x) a *
      cnt (n x) (l x) a))) else 0) ?_ hn
  have hn' := hn.comp (Primrec.fst (α := α) (β := ℕ))
  have hE' := hE.comp (Primrec.fst (α := α) (β := ℕ))
  have hl' := hl.comp (Primrec.fst (α := α) (β := ℕ))
  have hc := primrec_cnt hn' hl' Primrec.snd
  refine Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hc) ?_ (Primrec.const 0)
  exact Primrec.nat_mul.comp (primrec_arc hn' hE' hl' Primrec.snd Primrec.snd)
    (Primrec.nat_div.comp (primrec_DD hn')
      (Primrec.nat_mul.comp (primrec_kk hn' hl') (Primrec.nat_mul.comp hc hc)))

lemma primrec_Ys {n : α → ℕ} {E : α → List (ℕ × ℕ)} {l : α → List ℕ}
    (hn : Primrec n) (hE : Primrec E) (hl : Primrec l) :
    Primrec fun x => Ys (n x) (E x) (l x) := by
  unfold Ys
  refine primrec_sum_range (f := fun x a => if 0 < cnt (n x) (l x) a then
    ∑ b ∈ range (n x), (if 0 < cnt (n x) (l x) b then
      (if a < b then (arc (n x) (E x) (l x) a b + arc (n x) (E x) (l x) b a) *
        (DD (n x) / (kk (n x) (l x) * (kk (n x) (l x) - 1) * cnt (n x) (l x) a *
          cnt (n x) (l x) b)) else 0) else 0) else 0) ?_ hn
  have hn' := hn.comp (Primrec.fst (α := α) (β := ℕ))
  have hE' := hE.comp (Primrec.fst (α := α) (β := ℕ))
  have hl' := hl.comp (Primrec.fst (α := α) (β := ℕ))
  have hca := primrec_cnt hn' hl' Primrec.snd
  refine Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hca) ?_ (Primrec.const 0)
  refine primrec_sum_range (α := α × ℕ) (f := fun p b => if 0 < cnt (n p.1) (l p.1) b then
      (if p.2 < b then (arc (n p.1) (E p.1) (l p.1) p.2 b + arc (n p.1) (E p.1) (l p.1) b p.2) *
        (DD (n p.1) / (kk (n p.1) (l p.1) * (kk (n p.1) (l p.1) - 1) * cnt (n p.1) (l p.1) p.2 *
          cnt (n p.1) (l p.1) b)) else 0) else 0) ?_ hn'
  have hn'' := hn'.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hE'' := hE'.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hl'' := hl'.comp (Primrec.fst (α := α × ℕ) (β := ℕ))
  have hA : Primrec fun q : (α × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hB : Primrec fun q : (α × ℕ) × ℕ => q.2 := Primrec.snd
  have hcb := primrec_cnt hn'' hl'' hB
  have hca' := primrec_cnt hn'' hl'' hA
  have hk := primrec_kk hn'' hl''
  refine Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hcb) ?_ (Primrec.const 0)
  refine Primrec.ite (Primrec.nat_lt.comp hA hB) ?_ (Primrec.const 0)
  exact Primrec.nat_mul.comp
    (Primrec.nat_add.comp (primrec_arc hn'' hE'' hl'' hA hB) (primrec_arc hn'' hE'' hl'' hB hA))
    (Primrec.nat_div.comp (primrec_DD hn'')
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hk
        (Primrec.nat_sub.comp hk (Primrec.const 1))) hca') hcb))

lemma primrec_step {n : α → ℕ} {E : α → List (ℕ × ℕ)} {b l : α → List ℕ}
    (hn : Primrec n) (hE : Primrec E) (hb : Primrec b) (hl : Primrec l) :
    Primrec fun x => step (n x) (E x) (b x) (l x) := by
  unfold step
  exact Primrec.ite (Primrec.nat_lt.comp
    (Primrec.nat_add.comp (primrec_Xs hn hE hb) (primrec_Ys hn hE hl))
    (Primrec.nat_add.comp (primrec_Xs hn hE hl) (primrec_Ys hn hE hb))) hl hb

lemma primrec_allLists : Primrec₂ allLists := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => ([[]] : List (List ℕ)))
    (g := fun n (p : ℕ × List (List ℕ)) => p.2.flatMap (fun l => (List.range n).map (· :: l)))
    (Primrec.const _)
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).to₂
  refine h.of_eq (fun n j => ?_)
  induction j with
  | zero => rfl
  | succ j ih => rw [allLists, ← ih]

theorem primrec_bruteForce : Primrec₂ bruteForce := by
  have hn : Primrec fun p : ℕ × List (ℕ × ℕ) => p.1 := Primrec.fst
  have hE : Primrec fun p : ℕ × List (ℕ × ℕ) => p.2 := Primrec.snd
  exact Primrec.list_foldl (primrec_allLists.comp hn hn) (Primrec.const ([] : List ℕ))
    (primrec_step (hn.comp Primrec.fst) (hE.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂

end Computability

/-! ## The theorem of `statements/mo-84305.lean` -/

/-- **MO 84305.** There is an algorithm which, given a finite directed graph, finds a vertex
partition maximizing cohesion minus coupling, measured by the (Basic) Modularization Quality,
whose cohesion term is the asker's per-block edge density `#arcs inside / |block| ^ 2`. -/
theorem main :
    ∃ alg : ℕ → List (ℕ × ℕ) → List ℕ, Computable₂ alg ∧
      ∀ (n : ℕ) (E : List (ℕ × ℕ)) (c : Fin n → ℕ),
        MQ n E c ≤ MQ n E (ofLabels n (alg n E)) :=
  ⟨bruteForce, primrec_bruteForce.to_comp, bruteForce_optimal⟩

/-! ## Two facts about Basic MQ -/

section Bounds

variable {n : ℕ} (E : List (ℕ × ℕ)) (c : Fin n → ℕ)

lemma intra_nonneg (a : ℕ) : 0 ≤ intraConnectivity n E c a := by
  unfold intraConnectivity
  positivity

lemma intra_le_one {a : ℕ} (ha : a ∈ clusters c) : intraConnectivity n E c a ≤ 1 := by
  unfold intraConnectivity
  have hN : (0 : ℚ) < clusterSize c a := by exact_mod_cast clusterSize_pos_iff.2 ha
  rw [div_le_one (pow_pos hN 2), sq]
  exact_mod_cast arcsFromTo_le E c a a

lemma inter_nonneg (a b : ℕ) : 0 ≤ interConnectivity n E c a b := by
  unfold interConnectivity
  positivity

lemma inter_le_one {a b : ℕ} (ha : a ∈ clusters c) (hb : b ∈ clusters c) :
    interConnectivity n E c a b ≤ 1 := by
  unfold interConnectivity
  have hNa : (0 : ℚ) < clusterSize c a := by exact_mod_cast clusterSize_pos_iff.2 ha
  have hNb : (0 : ℚ) < clusterSize c b := by exact_mod_cast clusterSize_pos_iff.2 hb
  rw [div_le_one (by positivity)]
  have h1 : (arcsFromTo n E c a b : ℚ) ≤ clusterSize c a * clusterSize c b := by
    exact_mod_cast arcsFromTo_le E c a b
  have h2 : (arcsFromTo n E c b a : ℚ) ≤ clusterSize c b * clusterSize c a := by
    exact_mod_cast arcsFromTo_le E c b a
  linarith

/-- The number of pairs `a < b` in `S`, doubled, is `|S| (|S| - 1)`. -/
lemma two_mul_pairs (S : Finset ℕ) :
    2 * (∑ a ∈ S, ∑ _b ∈ S.filter (a < ·), (1 : ℚ)) = (S.card : ℚ) * ((S.card : ℚ) - 1) := by
  have key : ∀ a ∈ S, (∑ _b ∈ S.filter (a < ·), (1 : ℚ)) + (∑ _b ∈ S.filter (· < a), (1 : ℚ)) =
      (S.card : ℚ) - 1 := by
    intro a ha
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun b _ => show (if a < b then (1 : ℚ) else 0) +
        (if b < a then (1 : ℚ) else 0) = 1 - (if a = b then 1 else 0) by
      split_ifs <;> first | (exfalso; omega) | norm_num)]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq S a (fun _ => (1 : ℚ))]
    simp [ha]
  have swap : ∑ a ∈ S, ∑ _b ∈ S.filter (· < a), (1 : ℚ) =
      ∑ a ∈ S, ∑ _b ∈ S.filter (a < ·), (1 : ℚ) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  calc 2 * (∑ a ∈ S, ∑ _b ∈ S.filter (a < ·), (1 : ℚ))
      = ∑ a ∈ S, ((∑ _b ∈ S.filter (a < ·), (1 : ℚ)) + (∑ _b ∈ S.filter (· < a), (1 : ℚ))) := by
        rw [Finset.sum_add_distrib, swap]
        ring
    _ = ∑ _a ∈ S, ((S.card : ℚ) - 1) := Finset.sum_congr rfl key
    _ = (S.card : ℚ) * ((S.card : ℚ) - 1) := by simp; ring

/-- Basic MQ lies in `[-1, 1]`. -/
theorem MQ_mem_Icc : -1 ≤ MQ n E c ∧ MQ n E c ≤ 1 := by
  rw [MQ_eq]
  set S := clusters c
  set SA := ∑ a ∈ S, intraConnectivity n E c a
  set SE := ∑ a ∈ S, ∑ b ∈ S.filter (a < ·), interConnectivity n E c a b
  set P := ∑ a ∈ S, ∑ _b ∈ S.filter (a < ·), (1 : ℚ)
  have hA0 : 0 ≤ SA := Finset.sum_nonneg (fun a _ => intra_nonneg E c a)
  have hA1 : SA ≤ S.card := by
    calc SA ≤ ∑ _a ∈ S, (1 : ℚ) := Finset.sum_le_sum (fun a ha => intra_le_one E c ha)
      _ = S.card := by simp
  have hE0 : 0 ≤ SE :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => inter_nonneg E c a b))
  have hE1 : SE ≤ P := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum
    (fun b hb => inter_le_one E c ha (Finset.mem_filter.1 hb).1))
  have hPP : 2 * P = (S.card : ℚ) * ((S.card : ℚ) - 1) := two_mul_pairs S
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun _a _ => Finset.sum_nonneg (fun _b _ => zero_le_one))
  have hx : 0 ≤ 1 / (S.card : ℚ) * SA ∧ 1 / (S.card : ℚ) * SA ≤ 1 := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg S.card : (0 : ℚ) ≤ S.card) with h0 | hpos
    · rw [← h0]; simp
    · refine ⟨mul_nonneg (by positivity) hA0, ?_⟩
      rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]
      exact hA1
  have hy : 0 ≤ 1 / ((S.card : ℚ) * ((S.card : ℚ) - 1) / 2) * SE ∧
      1 / ((S.card : ℚ) * ((S.card : ℚ) - 1) / 2) * SE ≤ 1 := by
    rcases eq_or_lt_of_le (show (0 : ℚ) ≤ (S.card : ℚ) * ((S.card : ℚ) - 1) by linarith)
      with h0 | hpos
    · rw [← h0]; simp
    · refine ⟨mul_nonneg (one_div_pos.2 (by linarith)).le hE0, ?_⟩
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
      linarith
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

end Bounds

section Pathology

/-- Global arc-reversal invariance of `MQ` (Proposition 2(b)). -/
theorem MQ_arc_reversal {n : ℕ} (E : List (ℕ × ℕ)) (c : Fin n → ℕ) :
    MQ n (E.map Prod.swap) c = MQ n E c := by
  have harc : ∀ a b, arcsFromTo n (E.map Prod.swap) c a b = arcsFromTo n E c b a := by
    intro a b
    rw [arcsFromTo, arcsFromTo, Finset.card_filter, Finset.card_filter,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
    have hmem : ((u : ℕ), (v : ℕ)) ∈ E.map Prod.swap ↔ ((v : ℕ), (u : ℕ)) ∈ E := by
      rw [List.mem_map]
      exact ⟨fun ⟨⟨x, y⟩, hxy, heq⟩ => by
        simp only [Prod.swap, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hxy, fun h => ⟨((v : ℕ), (u : ℕ)), h, rfl⟩⟩
    exact if_congr (by simp only [toDigraph, hmem]; tauto) rfl rfl
  have hintra : ∀ a, intraConnectivity n (E.map Prod.swap) c a = intraConnectivity n E c a := by
    intro a; simp [intraConnectivity, harc]
  have hinter : ∀ a b, interConnectivity n (E.map Prod.swap) c a b =
      interConnectivity n E c a b := by
    intro a b; simp only [interConnectivity, harc]; ring
  simp only [MQ, hintra, hinter]

/-- Two complete loopy `K₃` clusters joined by a single bridge arc `2 → 3` (Corollary 3). -/
def twoLoopyK3BridgeE : List (ℕ × ℕ) :=
  ((List.range 3).flatMap (fun u => (List.range 3).map (fun v => (u, v)))) ++
  ((List.range 3).flatMap (fun u => (List.range 3).map (fun v => (u + 3, v + 3)))) ++
  [(2, 3)]

/-- Non-degeneracy on a weakly connected digraph: Basic MQ prefers the 2-cluster split
(`17/18`) over the 1-block collapse `{V}` (`19/36`). -/
theorem twoLoopyK3Bridge :
    MQ 6 twoLoopyK3BridgeE (fun v => if (v : ℕ) < 3 then 0 else 1) = 17 / 18 ∧
      MQ 6 twoLoopyK3BridgeE (fun _ => 0) = 19 / 36 ∧ (19 / 36 : ℚ) < 17 / 18 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩

/-- Bidirected `K₁₀` on `0, …, 9` plus the single arc `10 → 11` (vertices `Fin 12`). -/
def pathologyE : List (ℕ × ℕ) :=
  ((List.range 10).flatMap (fun u => ((List.range 10).filter (fun v => v != u)).map
    (fun v => (u, v)))) ++ [(10, 11)]

/-- Basic MQ prefers merging the two weak components: the component partition scores
`23/40`, the one-block partition `91/144 > 23/40`. -/
theorem pathology :
    MQ 12 pathologyE (fun v => if (v : ℕ) < 10 then 0 else 1) = 23 / 40 ∧
      MQ 12 pathologyE (fun _ => 0) = 91 / 144 ∧ (23 / 40 : ℚ) < 91 / 144 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩

end Pathology

end OMA.S_mo_84305
