import Mathlib

/-!
# Machine-Checked General Digraph Partitioning Structural Theorems (MO #84305)

This file provides complete, `sorry`-free Lean 4 formalizations and proofs of the core
general-digraph structural theorems accompanying `general_digraph_theory.md`:

1. **Part I — Conservation Identity & Monotone Coarse / WCC Degeneracy (Theorem 1.1)**:
   - `loopWeight_add_offDiagWeight`: $W_{\mathrm{loop}}(D) + W_{\mathrm{off}}(D) = W_{\mathrm{tot}}(D)$.
   - `conservation_setoid` & `SetPartition.inWeight_add_outWeight`:
     $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$ on both `Setoid V` and `SetPartition V`.
   - `monotone_coarse_optimal`: Any objective $F(W_{\mathrm{in}}, W_{\mathrm{out}})$ non-decreasing in cohesion
     and non-increasing in coupling attains its global maximum at the 1-block coarse partition $\{V\}$.
   - `outWeightSetoid_eq_zero_iff_wcc_le` & `strict_segment_maximizer_iff_wcc_le`:
     For any strictly conservation-monotone $F$ (e.g., $F(x, y) = x - \lambda y$ with $\lambda > -1$),
     the global maximizers are **precisely** the coarsenings of the weak-connected-component
     partition $\mathcal{P}_{\mathrm{WCC}}(D)$.

2. **Part II — Directed CPM Symmetrization, Traag Equilibrium Certificate, Comparative Statics
   & Leicht-Newman Flux-Imbalance Identity (Theorems 2.1 & 3.1)**:
   - `cpmTotal_eq_loopWeight_add_cpmObjective`: Self-loop invariance of CPM maximizers.
   - `cpmBlock_eq_half_sym_sum` & `cpmObjective_symmetrization_invariance`:
     Pairwise symmetrization equivalence $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) =
     \frac{1}{2}\sum_{C \in \mathcal{P}} \sum_{u \in C} \sum_{v \in C \setminus \{u\}} (w(u,v) + w(v,u) - 2\gamma)$,
     arc-reversal invariance, and the **Tournament Collapse Corollary** (`cpmObjective_eq_zero_of_const_sym`).
   - `cpm_maximizer_loose_coupling` & `cpm_maximizer_internal_cohesion`:
     **Traag's Necessary Local Optimality Certificate** (`merge` and `split` inequalities) proved via
     explicit `SetPartition.merge` and `SetPartition.split` constructions for every global maximizer.
   - `cpm_singleton_optimal_of_ge_max` & `cpm_comparative_statics`:
     Singleton collapse for $\gamma \ge \gamma_{\max}(D)$ and comparative statics monotonicity in $\gamma$.
   - `directedModularity_eq_symModularity_add_flux_sq`:
     **Exact Net-Flux Imbalance Identity** for Leicht-Newman Directed Modularity:
     $$Q_{\mathrm{dir}}(D, \mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P})
       + \frac{1}{4 m^2} \sum_{C \in \mathcal{P}} \bigl(W(C, V \setminus C) - W(V \setminus C, C)\bigr)^2.$$

3. **Part III — Directed Acyclic Quotient & SCC Condensation Refinement (Theorem 1.2)**:
   - `acyclicQuotient_le_scc`: Every partition $\mathcal{P}$ with an acyclic loopless quotient digraph
     $D / \mathcal{P}$ satisfies $\mathcal{P}_{\mathrm{SCC}}(D) \le \mathcal{P}$ (every SCC lies inside one block).
   - `isAcyclicQuotient_scc`: The SCC condensation $D / \mathcal{P}_{\mathrm{SCC}}(D)$ is itself acyclic,
     making $\mathcal{P}_{\mathrm{SCC}}(D)$ the unique $\le$-least element of $\{\mathcal{P} : D / \mathcal{P} \text{ is acyclic}\}$.
-/

namespace MO84305.StructuralTheorems

set_option linter.unusedSectionVars false

open Finset

-- ============================================================================
-- Part I: General Weighted Digraph Conservation & Monotone WCC Degeneracy
-- ============================================================================

section ConservationAndWCC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total directed arc weight $W_{\mathrm{tot}}(D) = \sum_{u, v \in V} w(u, v)$ (loops included). -/
def totalWeight (w : V → V → ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, w u v

/-- Total self-loop weight $W_{\mathrm{loop}}(D) = \sum_{v \in V} w(v, v)$. -/
def loopWeight (w : V → V → ℝ) : ℝ :=
  ∑ v : V, w v v

/-- Total off-diagonal arc weight $W_{\mathrm{off}}(D) = \sum_{u \in V} \sum_{v \ne u} w(u, v)$. -/
def offDiagWeight (w : V → V → ℝ) : ℝ :=
  ∑ u : V, ∑ v ∈ (univ : Finset V).erase u, w u v

/-- Decomposition $W_{\mathrm{loop}}(D) + W_{\mathrm{off}}(D) = W_{\mathrm{tot}}(D)$. -/
theorem loopWeight_add_offDiagWeight (w : V → V → ℝ) :
    loopWeight w + offDiagWeight w = totalWeight w := by
  unfold loopWeight offDiagWeight totalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.add_sum_erase (univ : Finset V) (fun v => w u v) (mem_univ u)

/-- Intra-partition arc weight $W_{\mathrm{in}}(\mathcal{P})$ for an equivalence relation `P : Setoid V`. -/
def inWeightSetoid (w : V → V → ℝ) (P : Setoid V) [DecidableRel P.r] : ℝ :=
  ∑ u : V, ∑ v : V, if P.r u v then w u v else 0

/-- Inter-partition cut arc weight $W_{\mathrm{out}}(\mathcal{P})$ for `P : Setoid V`. -/
def outWeightSetoid (w : V → V → ℝ) (P : Setoid V) [DecidableRel P.r] : ℝ :=
  ∑ u : V, ∑ v : V, if ¬ P.r u v then w u v else 0

/-- **Fundamental Conservation Identity (`Setoid` form)**:
    $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$. -/
theorem conservation_setoid (w : V → V → ℝ) (P : Setoid V) [DecidableRel P.r] :
    inWeightSetoid w P + outWeightSetoid w P = totalWeight w := by
  unfold inWeightSetoid outWeightSetoid totalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : P.r u v <;> simp [h]

/-- The coarse 1-block equivalence relation $\{V\}$ where all vertices are equivalent. -/
def coarseSetoid (V : Type*) : Setoid V where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun h => h, fun h _ => h⟩

instance : DecidableRel (coarseSetoid V).r := fun _ _ => isTrue trivial

@[simp]
lemma coarseSetoid_rel (u v : V) : (coarseSetoid V) u v := trivial

@[simp]
theorem inWeightSetoid_coarse (w : V → V → ℝ) :
    inWeightSetoid w (coarseSetoid V) = totalWeight w := by
  simp [inWeightSetoid, totalWeight]

@[simp]
theorem outWeightSetoid_coarse (w : V → V → ℝ) :
    outWeightSetoid w (coarseSetoid V) = 0 := by
  simp [outWeightSetoid]

theorem inWeightSetoid_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] : 0 ≤ inWeightSetoid w P := by
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  by_cases h : P.r u v <;> simp [h, hw u v]

theorem outWeightSetoid_nonneg {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] : 0 ≤ outWeightSetoid w P := by
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  by_cases h : P.r u v <;> simp [h, hw u v]

theorem outWeightSetoid_le_offDiagWeight {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] : outWeightSetoid w P ≤ offDiagWeight w := by
  unfold outWeightSetoid offDiagWeight
  apply Finset.sum_le_sum
  intro u _
  have hdiag : (if ¬ P.r u u then w u u else 0) = 0 := by
    simp
  rw [← Finset.add_sum_erase (univ : Finset V) (fun v => if ¬ P.r u v then w u v else 0) (mem_univ u),
      hdiag, zero_add]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : P.r u v <;> simp [h, hw u v]

theorem outWeightSetoid_le_totalWeight {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] : outWeightSetoid w P ≤ totalWeight w := by
  have hcons := conservation_setoid w P
  have hin := inWeightSetoid_nonneg hw P
  linarith

theorem inWeightSetoid_le_totalWeight {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] : inWeightSetoid w P ≤ totalWeight w := by
  have hcons := conservation_setoid w P
  have hout := outWeightSetoid_nonneg hw P
  linarith

/-- **Monotone Coarse Collapse (Theorem 1.1(2))**:
    If $F(x, y)$ is non-decreasing in $x = W_{\mathrm{in}} \ge 0$ and non-increasing in
    $y = W_{\mathrm{out}} \ge 0$ on $\mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$,
    then the 1-block coarse partition $\{V\}$ is always a global maximizer. -/
theorem monotone_coarse_optimal {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (F : ℝ → ℝ → ℝ)
    (hF : ∀ x₁ x₂ y₁ y₂, 0 ≤ x₂ → x₂ ≤ x₁ → 0 ≤ y₁ → y₁ ≤ y₂ → F x₂ y₂ ≤ F x₁ y₁)
    (P : Setoid V) [DecidableRel P.r] :
    F (inWeightSetoid w P) (outWeightSetoid w P) ≤
      F (inWeightSetoid w (coarseSetoid V)) (outWeightSetoid w (coarseSetoid V)) := by
  rw [inWeightSetoid_coarse, outWeightSetoid_coarse]
  exact hF _ _ _ _ (inWeightSetoid_nonneg hw P) (inWeightSetoid_le_totalWeight hw P)
    le_rfl (outWeightSetoid_nonneg hw P)

/-- Weak-connected-component equivalence relation generated by positive-weight arcs $w(u, v) > 0$. -/
def wccSetoid (w : V → V → ℝ) : Setoid V where
  r := Relation.EqvGen (fun u v => 0 < w u v)
  iseqv :=
    ⟨Relation.EqvGen.refl,
     fun h => Relation.EqvGen.symm _ _ h,
     fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Cut weight $W_{\mathrm{out}}(\mathcal{P}) = 0$ iff $\mathcal{P}_{\mathrm{WCC}}(D) \le \mathcal{P}$. -/
theorem outWeightSetoid_eq_zero_iff_wcc_le {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (P : Setoid V) [DecidableRel P.r] :
    outWeightSetoid w P = 0 ↔ wccSetoid w ≤ P := by
  have hterm_nonneg : ∀ u v : V, 0 ≤ (if ¬ P.r u v then w u v else 0) := by
    intro u v; by_cases h : P.r u v <;> simp [h, hw u v]
  constructor
  · intro hzero x y hxy
    have hall : ∀ u v : V, 0 < w u v → P.r u v := by
      intro u v hpos
      have hu : ∑ z : V, (if ¬ P.r u z then w u z else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
          Finset.sum_nonneg (fun b _ => hterm_nonneg a b))).mp hzero u (mem_univ u)
      have huv : (if ¬ P.r u v then w u v else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nonneg u b)).mp hu v (mem_univ v)
      by_contra hnot
      rw [if_pos hnot] at huv
      linarith
    induction hxy with
    | rel a b hab => exact hall a b hab
    | refl a => exact P.iseqv.refl a
    | symm a b _ ih => exact P.iseqv.symm ih
    | trans a b c _ _ ih₁ ih₂ => exact P.iseqv.trans ih₁ ih₂
  · intro hle
    unfold outWeightSetoid
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    by_cases h : P.r u v
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      by_contra hne
      have hpos : 0 < w u v := lt_of_le_of_ne (hw u v) (Ne.symm hne)
      exact h (hle (Relation.EqvGen.rel u v hpos))

/-- **Exact Principal-Filter Characterization of Global Maximizers (Theorem 1.1(3))**:
    For any $F$ strictly decreasing in cut weight $\Delta \in (0, W_{\mathrm{off}}(D)]$ along the
    attainable conservation segment $(W_{\mathrm{tot}}(D) - \Delta, \Delta)$, $\mathcal{P}$ is a
    global maximizer iff $\mathcal{P}_{\mathrm{WCC}}(D) \le \mathcal{P}$. -/
theorem strict_segment_maximizer_iff_wcc_le {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (F : ℝ → ℝ → ℝ)
    (hStrict : ∀ Δ : ℝ, 0 < Δ → Δ ≤ offDiagWeight w →
      F (totalWeight w - Δ) Δ < F (totalWeight w) 0)
    (P : Setoid V) [DecidableRel P.r] :
    (∀ (Q : Setoid V) [DecidableRel Q.r],
      F (inWeightSetoid w Q) (outWeightSetoid w Q) ≤
        F (inWeightSetoid w P) (outWeightSetoid w P)) ↔
      wccSetoid w ≤ P := by
  constructor
  · intro hmax
    have htop := hmax (coarseSetoid V)
    rw [inWeightSetoid_coarse, outWeightSetoid_coarse] at htop
    have hcons := conservation_setoid w P
    have h_in_eq : inWeightSetoid w P = totalWeight w - outWeightSetoid w P := by linarith
    rw [h_in_eq] at htop
    have hout_eq : outWeightSetoid w P = 0 := by
      by_contra hne
      have hpos : 0 < outWeightSetoid w P :=
        lt_of_le_of_ne (outWeightSetoid_nonneg hw P) (Ne.symm hne)
      have hlt := hStrict _ hpos (outWeightSetoid_le_offDiagWeight hw P)
      linarith
    exact (outWeightSetoid_eq_zero_iff_wcc_le hw P).mp hout_eq
  · intro hle Q _
    have houtP : outWeightSetoid w P = 0 := (outWeightSetoid_eq_zero_iff_wcc_le hw P).mpr hle
    have hinP : inWeightSetoid w P = totalWeight w := by
      have hcons := conservation_setoid w P; linarith
    rw [hinP, houtP]
    have hconsQ := conservation_setoid w Q
    have hinQ : inWeightSetoid w Q = totalWeight w - outWeightSetoid w Q := by linarith
    rw [hinQ]
    by_cases hQ : outWeightSetoid w Q = 0
    · rw [hQ, sub_zero]
    · have hposQ : 0 < outWeightSetoid w Q :=
        lt_of_le_of_ne (outWeightSetoid_nonneg hw Q) (Ne.symm hQ)
      exact le_of_lt (hStrict _ hposQ (outWeightSetoid_le_offDiagWeight hw Q))

end ConservationAndWCC

-- ============================================================================
-- Part II: Explicit Set Partitions, Directed CPM, Traag Equilibrium Certificate
--          & Leicht-Newman Flux-Imbalance Identity
-- ============================================================================

section SetPartitionsAndCPM

/-- Explicit set partition $\mathcal{P} \in \Pi(V)$ into non-empty pairwise disjoint `Finset V` blocks
    covering `V`. -/
structure SetPartition (V : Type*) [Fintype V] [DecidableEq V] where
  parts : Finset (Finset V)
  nonempty_of_mem : ∀ {C}, C ∈ parts → C.Nonempty
  disjoint_of_mem : ∀ {C D}, C ∈ parts → D ∈ parts → C ≠ D → Disjoint C D
  cover : ∀ v : V, ∃ C ∈ parts, v ∈ C

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma SetPartition.biUnion_parts (P : SetPartition V) :
    P.parts.biUnion id = (univ : Finset V) := by
  ext v
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact P.cover v

lemma SetPartition.pairwiseDisjoint_parts (P : SetPartition V) :
    (P.parts : Set (Finset V)).PairwiseDisjoint id := by
  intro C hC D hD hCD
  exact P.disjoint_of_mem hC hD hCD

/-- Partition-of-unity summation: $\sum_{C \in \mathcal{P}} \sum_{u \in C} f(u) = \sum_{u \in V} f(u)$. -/
theorem SetPartition.sum_parts (P : SetPartition V) (f : V → ℝ) :
    (∑ C ∈ P.parts, ∑ u ∈ C, f u) = ∑ u : V, f u := by
  have hbi := Finset.sum_biUnion (t := id) P.pairwiseDisjoint_parts (f := f)
  simp only [P.biUnion_parts, id_eq] at hbi
  exact hbi.symm

/-- Directed arc weight from subset $A$ to subset $B$: $W(A, B) = \sum_{u \in A} \sum_{v \in B} w(u, v)$. -/
def cutWeight (w : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ B, w u v

/-- Total internal weight $W(C, C)$ (including loops) of block $C$. -/
def blockWeight (w : V → V → ℝ) (C : Finset V) : ℝ :=
  ∑ u ∈ C, ∑ v ∈ C, w u v

/-- Strict off-diagonal internal weight $W_{\mathrm{in}}^{\neq}(C) = \sum_{u \in C} \sum_{v \in C \setminus \{u\}} w(u, v)$. -/
def blockWeightOff (w : V → V → ℝ) (C : Finset V) : ℝ :=
  ∑ u ∈ C, ∑ v ∈ C.erase u, w u v

/-- Intra-partition weight $W_{\mathrm{in}}(\mathcal{P})$ on `SetPartition V`. -/
def SetPartition.inWeight (w : V → V → ℝ) (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, blockWeight w C

/-- Inter-partition cut weight $W_{\mathrm{out}}(\mathcal{P})$ on `SetPartition V`. -/
def SetPartition.outWeight (w : V → V → ℝ) (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, ∑ D ∈ P.parts.erase C, cutWeight w C D

/-- **Fundamental Conservation Identity (`SetPartition` form)**:
    $W_{\mathrm{in}}(\mathcal{P}) + W_{\mathrm{out}}(\mathcal{P}) = W_{\mathrm{tot}}(D)$. -/
theorem SetPartition.inWeight_add_outWeight (w : V → V → ℝ) (P : SetPartition V) :
    P.inWeight w + P.outWeight w = totalWeight w := by
  unfold SetPartition.inWeight SetPartition.outWeight blockWeight cutWeight totalWeight
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ C ∈ P.parts,
      (∑ u ∈ C, ∑ v ∈ C, w u v) + (∑ D ∈ P.parts.erase C, ∑ u ∈ C, ∑ v ∈ D, w u v) =
        ∑ u ∈ C, ∑ v : V, w u v := by
    intro C hC
    have hswap : (∑ D ∈ P.parts.erase C, ∑ u ∈ C, ∑ v ∈ D, w u v) =
        ∑ u ∈ C, ∑ D ∈ P.parts.erase C, ∑ v ∈ D, w u v := Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.add_sum_erase P.parts (fun D => ∑ v ∈ D, w u v) hC]
    exact P.sum_parts (fun v => w u v)
  rw [Finset.sum_congr rfl hinner]
  exact P.sum_parts (fun u => ∑ v : V, w u v)

lemma blockWeight_eq_loop_add_off (w : V → V → ℝ) (C : Finset V) :
    blockWeight w C = (∑ u ∈ C, w u u) + blockWeightOff w C := by
  unfold blockWeight blockWeightOff
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  exact (Finset.add_sum_erase C (fun v => w u v) hu).symm

lemma sum_erase_one_eq_card_mul_sub_one (C : Finset V) :
    (∑ u ∈ C, ∑ _v ∈ C.erase u, (1 : ℝ)) = (C.card : ℝ) * ((C.card : ℝ) - 1) := by
  have h1 : ∀ u ∈ C, (∑ _v ∈ C.erase u, (1 : ℝ)) = (C.card : ℝ) - 1 := by
    intro u hu
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hu]
    have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨u, hu⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]

/-- Off-diagonal CPM contribution of a single block $C$: $W_{\mathrm{in}}^{\neq}(C) - \gamma |C|(|C|-1)$. -/
def cpmBlock (w : V → V → ℝ) (γ : ℝ) (C : Finset V) : ℝ :=
  blockWeightOff w C - γ * ((C.card : ℝ) * ((C.card : ℝ) - 1))

/-- Off-diagonal Directed CPM objective $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma)$. -/
def cpmObjective (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, cpmBlock w γ C

/-- Total Directed CPM objective $\Phi_{\mathrm{CPM}}^{\mathrm{tot}}(\mathcal{P}; \gamma)$ (loops included). -/
def cpmTotalObjective (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, (blockWeight w C - γ * ((C.card : ℝ) * ((C.card : ℝ) - 1)))

/-- **Self-Loop Invariance of CPM Maximizers (Theorem 2.1(1))**:
    $\Phi_{\mathrm{CPM}}^{\mathrm{tot}}(\mathcal{P}; \gamma) = W_{\mathrm{loop}}(D) + \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma)$. -/
theorem cpmTotal_eq_loopWeight_add_cpmObjective (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V) :
    cpmTotalObjective w γ P = loopWeight w + cpmObjective w γ P := by
  unfold cpmTotalObjective cpmObjective cpmBlock loopWeight
  have hsplit : ∀ C ∈ P.parts,
      blockWeight w C - γ * ((C.card : ℝ) * ((C.card : ℝ) - 1)) =
        (∑ u ∈ C, w u u) + (blockWeightOff w C - γ * ((C.card : ℝ) * ((C.card : ℝ) - 1))) := by
    intro C _
    rw [blockWeight_eq_loop_add_off]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, P.sum_parts]

lemma blockWeightOff_swap (w : V → V → ℝ) (C : Finset V) :
    (∑ u ∈ C, ∑ v ∈ C.erase u, w v u) = blockWeightOff w C := by
  have hL : (∑ u ∈ C, ∑ v ∈ C.erase u, w v u) + (∑ u ∈ C, w u u) = ∑ u ∈ C, ∑ v ∈ C, w v u := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [add_comm]
    exact Finset.add_sum_erase C (fun v => w v u) hu
  have hR : blockWeightOff w C + (∑ u ∈ C, w u u) = ∑ u ∈ C, ∑ v ∈ C, w u v := by
    rw [add_comm, ← blockWeight_eq_loop_add_off]; rfl
  have hcomm : (∑ u ∈ C, ∑ v ∈ C, w v u) = ∑ u ∈ C, ∑ v ∈ C, w u v := by
    exact Finset.sum_comm
  linarith

/-- **Directed CPM Pairwise Symmetrization Equivalence (Block Form, Theorem 2.1(1))**:
    $W_{\mathrm{in}}^{\neq}(C) - \gamma |C|(|C|-1) = \frac{1}{2} \sum_{u \in C} \sum_{v \in C \setminus \{u\}} (w(u,v) + w(v,u) - 2\gamma)$. -/
theorem cpmBlock_eq_half_sym_sum (w : V → V → ℝ) (γ : ℝ) (C : Finset V) :
    cpmBlock w γ C =
      (1 / 2 : ℝ) * ∑ u ∈ C, ∑ v ∈ C.erase u, (w u v + w v u - 2 * γ) := by
  have hsum : (∑ u ∈ C, ∑ v ∈ C.erase u, (w u v + w v u - 2 * γ)) =
      blockWeightOff w C + (∑ u ∈ C, ∑ v ∈ C.erase u, w v u) -
        (2 * γ) * (∑ u ∈ C, ∑ _v ∈ C.erase u, (1 : ℝ)) := by
    unfold blockWeightOff
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hconst : (∑ u ∈ C, ∑ _v ∈ C.erase u, (2 * γ)) =
        (2 * γ) * (∑ u ∈ C, ∑ _v ∈ C.erase u, (1 : ℝ)) := by
      simp only [Finset.mul_sum, mul_one]
    linarith
  rw [hsum, blockWeightOff_swap, sum_erase_one_eq_card_mul_sub_one]
  unfold cpmBlock
  ring

/-- **Directed CPM Symmetrization Invariance**: Any two digraphs sharing the same symmetrized
    off-diagonal pair weights $w_1(u,v) + w_1(v,u) = w_2(u,v) + w_2(v,u)$ have identical CPM value
    on every partition. -/
theorem cpmObjective_symmetrization_invariance {w₁ w₂ : V → V → ℝ} (γ : ℝ)
    (hsym : ∀ u v : V, u ≠ v → w₁ u v + w₁ v u = w₂ u v + w₂ v u)
    (P : SetPartition V) :
    cpmObjective w₁ γ P = cpmObjective w₂ γ P := by
  unfold cpmObjective
  apply Finset.sum_congr rfl
  intro C _
  rw [cpmBlock_eq_half_sym_sum w₁, cpmBlock_eq_half_sym_sum w₂]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v hv
  have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  rw [hsym u v hne]

/-- **Tournament Collapse Corollary (Theorem 2.1(2))**: Whenever $w(u,v) + w(v,u) = 2\gamma$ for all
    $u \ne v$ (e.g., every unweighted tournament at $\gamma = 1/2$), $\Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) = 0$
    for **every** partition $\mathcal{P} \in \Pi(V)$. -/
theorem cpmObjective_eq_zero_of_const_sym {w : V → V → ℝ} (γ : ℝ)
    (htourn : ∀ u v : V, u ≠ v → w u v + w v u = 2 * γ)
    (P : SetPartition V) :
    cpmObjective w γ P = 0 := by
  unfold cpmObjective
  apply Finset.sum_eq_zero
  intro C _
  rw [cpmBlock_eq_half_sym_sum, mul_eq_zero]
  right
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro v hv
  have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  rw [htourn u v hne, sub_self]

/-- **Fundamental Disjoint Block Union Identity for Directed CPM**:
    Merging disjoint blocks $S$ and $T$ changes CPM by $W(S, T) + W(T, S) - 2\gamma |S|\,|T|$. -/
theorem cpmBlock_union_disjoint (w : V → V → ℝ) (γ : ℝ) {S T : Finset V}
    (hST : Disjoint S T) :
    cpmBlock w γ (S ∪ T) =
      cpmBlock w γ S + cpmBlock w γ T +
        (cutWeight w S T + cutWeight w T S - 2 * γ * (S.card : ℝ) * (T.card : ℝ)) := by
  have hbw : blockWeight w (S ∪ T) =
      blockWeight w S + blockWeight w T + cutWeight w S T + cutWeight w T S := by
    unfold blockWeight cutWeight
    rw [Finset.sum_union hST]
    have h1 : (∑ u ∈ S, ∑ v ∈ S ∪ T, w u v) =
        (∑ u ∈ S, ∑ v ∈ S, w u v) + (∑ u ∈ S, ∑ v ∈ T, w u v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_union hST)
    have h2 : (∑ u ∈ T, ∑ v ∈ S ∪ T, w u v) =
        (∑ u ∈ T, ∑ v ∈ S, w u v) + (∑ u ∈ T, ∑ v ∈ T, w u v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_union hST)
    rw [h1, h2]
    ring
  have hdiag : (∑ u ∈ S ∪ T, w u u) = (∑ u ∈ S, w u u) + (∑ u ∈ T, w u u) :=
    Finset.sum_union hST
  have hoff : blockWeightOff w (S ∪ T) =
      blockWeightOff w S + blockWeightOff w T + cutWeight w S T + cutWeight w T S := by
    have e1 := blockWeight_eq_loop_add_off w (S ∪ T)
    have e2 := blockWeight_eq_loop_add_off w S
    have e3 := blockWeight_eq_loop_add_off w T
    linarith
  have hcard : ((S ∪ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hST, Nat.cast_add]
  unfold cpmBlock
  rw [hoff, hcard]
  ring

/-- Merge two distinct blocks $C \ne D$ of `P : SetPartition V` into $C \cup D$. -/
def SetPartition.merge (P : SetPartition V) {C D : Finset V}
    (hC : C ∈ P.parts) (hD : D ∈ P.parts) (_hCD : C ≠ D) : SetPartition V where
  parts := insert (C ∪ D) ((P.parts.erase C).erase D)
  nonempty_of_mem := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hrest
    · exact (P.nonempty_of_mem hC).mono Finset.subset_union_left
    · exact P.nonempty_of_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrest))
  disjoint_of_mem := by
    intro X Y hX hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hXrest
    · rcases Finset.mem_insert.mp hY with rfl | hYrest
      · exact (hXY rfl).elim
      · have hYD : Y ≠ D := (Finset.mem_erase.mp hYrest).1
        have hYC : Y ≠ C := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hYrest)).1
        have hYmem : Y ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYrest)
        exact Finset.disjoint_union_left.mpr
          ⟨P.disjoint_of_mem hC hYmem hYC.symm, P.disjoint_of_mem hD hYmem hYD.symm⟩
    · rcases Finset.mem_insert.mp hY with rfl | hYrest
      · have hXD : X ≠ D := (Finset.mem_erase.mp hXrest).1
        have hXC : X ≠ C := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hXrest)).1
        have hXmem : X ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXrest)
        exact Finset.disjoint_union_right.mpr
          ⟨P.disjoint_of_mem hXmem hC hXC, P.disjoint_of_mem hXmem hD hXD⟩
      · exact P.disjoint_of_mem
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hXrest))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYrest)) hXY
  cover := by
    intro v
    rcases P.cover v with ⟨B, hB, hv⟩
    by_cases hBC : B = C
    · rw [hBC] at hv
      exact ⟨C ∪ D, Finset.mem_insert_self _ _, Finset.mem_union_left _ hv⟩
    · by_cases hBD : B = D
      · rw [hBD] at hv
        exact ⟨C ∪ D, Finset.mem_insert_self _ _, Finset.mem_union_right _ hv⟩
      · refine ⟨B, Finset.mem_insert_of_mem ?_, hv⟩
        exact Finset.mem_erase.mpr ⟨hBD, Finset.mem_erase.mpr ⟨hBC, hB⟩⟩

lemma SetPartition.cpmObjective_merge (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V)
    {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts) (hCD : C ≠ D) :
    cpmObjective w γ (P.merge hC hD hCD) =
      cpmObjective w γ P +
        (cutWeight w C D + cutWeight w D C - 2 * γ * (C.card : ℝ) * (D.card : ℝ)) := by
  unfold cpmObjective SetPartition.merge
  have hnotmem : C ∪ D ∉ (P.parts.erase C).erase D := by
    intro hmem
    have hBC : C ∪ D ≠ C := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1
    have hBparts : C ∪ D ∈ P.parts := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hdisj : Disjoint (C ∪ D) C := P.disjoint_of_mem hBparts hC hBC
    rcases P.nonempty_of_mem hC with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_union_left _ hx) hx
  rw [Finset.sum_insert hnotmem]
  have hD_in : D ∈ P.parts.erase C := Finset.mem_erase.mpr ⟨hCD.symm, hD⟩
  have herase1 := Finset.add_sum_erase (P.parts.erase C) (cpmBlock w γ) hD_in
  have herase2 := Finset.add_sum_erase P.parts (cpmBlock w γ) hC
  have hunion := cpmBlock_union_disjoint w γ (P.disjoint_of_mem hC hD hCD)
  linarith

/-- **Traag Loose-Coupling Optimality Certificate (`merge` inequality, Theorem 2.1(4)(ii))**:
    In any global maximizer $\mathcal{P}^*$ of Directed CPM, every pair of distinct blocks
    $C \ne D \in \mathcal{P}^*$ satisfies $W(C, D) + W(D, C) \le 2\gamma |C|\,|D|$. -/
theorem cpm_maximizer_loose_coupling (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V)
    (hmax : ∀ Q : SetPartition V, cpmObjective w γ Q ≤ cpmObjective w γ P)
    {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts) (hCD : C ≠ D) :
    cutWeight w C D + cutWeight w D C ≤ 2 * γ * (C.card : ℝ) * (D.card : ℝ) := by
  have hle := hmax (P.merge hC hD hCD)
  rw [SetPartition.cpmObjective_merge] at hle
  linarith

/-- Split a block $C \in P.\mathrm{parts}$ into two non-empty disjoint subsets $S, T$ with $S \cup T = C$. -/
def SetPartition.split (P : SetPartition V) {C S T : Finset V}
    (hC : C ∈ P.parts) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : Disjoint S T) (hU : S ∪ T = C) : SetPartition V where
  parts := insert S (insert T (P.parts.erase C))
  nonempty_of_mem := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX1
    · exact hS
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2
      · exact hT
      · exact P.nonempty_of_mem (Finset.mem_of_mem_erase hX2)
  disjoint_of_mem := by
    intro X Y hX hY hXY
    have hSC : S ⊆ C := hU ▸ Finset.subset_union_left
    have hTC : T ⊆ C := hU ▸ Finset.subset_union_right
    rcases Finset.mem_insert.mp hX with rfl | hX1
    · rcases Finset.mem_insert.mp hY with rfl | hY1
      · exact (hXY rfl).elim
      · rcases Finset.mem_insert.mp hY1 with rfl | hY2
        · exact hST
        · have hYdisj := P.disjoint_of_mem hC (Finset.mem_of_mem_erase hY2)
            (Finset.mem_erase.mp hY2).1.symm
          exact Disjoint.mono_left hSC hYdisj
    · rcases Finset.mem_insert.mp hX1 with rfl | hX2
      · rcases Finset.mem_insert.mp hY with rfl | hY1
        · exact hST.symm
        · rcases Finset.mem_insert.mp hY1 with rfl | hY2
          · exact (hXY rfl).elim
          · have hYdisj := P.disjoint_of_mem hC (Finset.mem_of_mem_erase hY2)
              (Finset.mem_erase.mp hY2).1.symm
            exact Disjoint.mono_left hTC hYdisj
      · have hXdisj := P.disjoint_of_mem (Finset.mem_of_mem_erase hX2) hC
          (Finset.mem_erase.mp hX2).1
        rcases Finset.mem_insert.mp hY with rfl | hY1
        · exact Disjoint.mono_right hSC hXdisj
        · rcases Finset.mem_insert.mp hY1 with rfl | hY2
          · exact Disjoint.mono_right hTC hXdisj
          · exact P.disjoint_of_mem (Finset.mem_of_mem_erase hX2)
              (Finset.mem_of_mem_erase hY2) hXY
  cover := by
    intro v
    rcases P.cover v with ⟨B, hB, hv⟩
    by_cases hBC : B = C
    · rw [hBC, ← hU] at hv
      rcases Finset.mem_union.mp hv with hvS | hvT
      · exact ⟨S, Finset.mem_insert_self _ _, hvS⟩
      · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hvT⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hBC, hB⟩)), hv⟩

lemma SetPartition.cpmObjective_split (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V)
    {C S T : Finset V} (hC : C ∈ P.parts) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : Disjoint S T) (hU : S ∪ T = C) :
    cpmObjective w γ P =
      cpmObjective w γ (P.split hC hS hT hST hU) +
        (cutWeight w S T + cutWeight w T S - 2 * γ * (S.card : ℝ) * (T.card : ℝ)) := by
  unfold cpmObjective SetPartition.split
  have hS_ne_T : S ≠ T := by
    intro hEq
    rcases hS with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hST hx (hEq ▸ hx)
  have hS_not_erase : S ∉ P.parts.erase C := by
    intro hmem
    have hdisj := P.disjoint_of_mem (Finset.mem_of_mem_erase hmem) hC (Finset.mem_erase.mp hmem).1
    rcases hS with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (hU ▸ Finset.mem_union_left _ hx)
  have hT_not_erase : T ∉ P.parts.erase C := by
    intro hmem
    have hdisj := P.disjoint_of_mem (Finset.mem_of_mem_erase hmem) hC (Finset.mem_erase.mp hmem).1
    rcases hT with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hdisj hx (hU ▸ Finset.mem_union_right _ hx)
  have hS_not_ins : S ∉ insert T (P.parts.erase C) := by
    simp [Finset.mem_insert, hS_ne_T, hS_not_erase]
  rw [Finset.sum_insert hS_not_ins, Finset.sum_insert hT_not_erase]
  have herase := Finset.add_sum_erase P.parts (cpmBlock w γ) hC
  have hunion := hU ▸ cpmBlock_union_disjoint w γ hST
  linarith

/-- **Traag Internal-Cohesion Optimality Certificate (`split` inequality, Theorem 2.1(4)(i))**:
    In any global maximizer $\mathcal{P}^*$ of Directed CPM, every block $C \in \mathcal{P}^*$ and
    every non-trivial split $C = S \sqcup T$ ($S, T \ne \emptyset$) satisfies
    $2\gamma |S|\,|T| \le W(S, T) + W(T, S)$. -/
theorem cpm_maximizer_internal_cohesion (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V)
    (hmax : ∀ Q : SetPartition V, cpmObjective w γ Q ≤ cpmObjective w γ P)
    {C S T : Finset V} (hC : C ∈ P.parts) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : Disjoint S T) (hU : S ∪ T = C) :
    2 * γ * (S.card : ℝ) * (T.card : ℝ) ≤ cutWeight w S T + cutWeight w T S := by
  have hle := hmax (P.split hC hS hT hST hU)
  have heq := SetPartition.cpmObjective_split w γ P hC hS hT hST hU
  linarith

/-- The singleton set partition $\mathcal{P}_{\mathrm{sing}} = \{\{v\} : v \in V\}$. -/
def SetPartition.singletons (V : Type*) [Fintype V] [DecidableEq V] : SetPartition V where
  parts := (univ : Finset V).image (fun v => ({v} : Finset V))
  nonempty_of_mem := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
    exact Finset.singleton_nonempty v
  disjoint_of_mem := by
    intro C D hC hD hCD
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h => hCD (by rw [h])
    exact Finset.disjoint_singleton.mpr huv
  cover := by
    intro v
    exact ⟨{v}, Finset.mem_image.mpr ⟨v, mem_univ v, rfl⟩, Finset.mem_singleton_self v⟩

@[simp]
theorem cpmObjective_singletons (w : V → V → ℝ) (γ : ℝ) :
    cpmObjective w γ (SetPartition.singletons V) = 0 := by
  unfold cpmObjective SetPartition.singletons
  apply Finset.sum_eq_zero
  intro C hC
  rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
  simp [cpmBlock, blockWeightOff]

/-- **Singleton-Collapse Optimality for $\gamma \ge \gamma_{\max}(D)$ (Theorem 2.1(2))**. -/
theorem cpm_singleton_optimal_of_ge_max (w : V → V → ℝ) (γ : ℝ)
    (hmax : ∀ u v : V, u ≠ v → w u v + w v u ≤ 2 * γ)
    (P : SetPartition V) :
    cpmObjective w γ P ≤ cpmObjective w γ (SetPartition.singletons V) := by
  rw [cpmObjective_singletons]
  unfold cpmObjective
  apply Finset.sum_nonpos
  intro C _
  rw [cpmBlock_eq_half_sym_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply Finset.sum_nonpos; intro u _
  apply Finset.sum_nonpos; intro v hv
  have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
  linarith [hmax u v hne]

/-- Total ordered intra-cluster off-diagonal pair count $N_{\mathrm{in}}(\mathcal{P}) = \sum_{C \in \mathcal{P}} |C|(|C|-1)$. -/
def intraPairs (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, (C.card : ℝ) * ((C.card : ℝ) - 1)

/-- Total off-diagonal intra-cluster arc weight $W_{\mathrm{in}}^{\neq}(\mathcal{P})$. -/
def intraWeightOff (w : V → V → ℝ) (P : SetPartition V) : ℝ :=
  ∑ C ∈ P.parts, blockWeightOff w C

lemma cpmObjective_eq_intraWeightOff_sub (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V) :
    cpmObjective w γ P = intraWeightOff w P - γ * intraPairs P := by
  unfold cpmObjective cpmBlock intraWeightOff intraPairs
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The 1-block coarse partition $\{V\} \in \Pi(V)$ for non-empty $V$. -/
def SetPartition.coarse (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    SetPartition V where
  parts := {univ}
  nonempty_of_mem := by
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact Finset.univ_nonempty
  disjoint_of_mem := by
    intro C D hC hD hCD
    rw [Finset.mem_singleton.mp hC, Finset.mem_singleton.mp hD] at hCD
    exact (hCD rfl).elim
  cover := fun v => ⟨univ, Finset.mem_singleton_self _, mem_univ v⟩

/-- Total ordered inter-cluster pair count $N_{\mathrm{out}}(\mathcal{P}) = n(n-1) - N_{\mathrm{in}}(\mathcal{P})$. -/
def interPairs (P : SetPartition V) : ℝ :=
  (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) - intraPairs P

lemma SetPartition.inWeight_eq_loop_add_intraWeightOff (w : V → V → ℝ) (P : SetPartition V) :
    P.inWeight w = loopWeight w + intraWeightOff w P := by
  unfold SetPartition.inWeight intraWeightOff loopWeight
  have h1 : ∀ C ∈ P.parts, blockWeight w C = (∑ u ∈ C, w u u) + blockWeightOff w C :=
    fun C _ => blockWeight_eq_loop_add_off w C
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, P.sum_parts]

/-- **Exact Coarse-vs-Arbitrary CPM Difference Identity (Theorem 2.1(2))**:
    $\Phi_{\mathrm{CPM}}^{\neq}(\{V\}; \gamma) - \Phi_{\mathrm{CPM}}^{\neq}(\mathcal{P}; \gamma) = W_{\mathrm{out}}(\mathcal{P}) - \gamma N_{\mathrm{out}}(\mathcal{P})$. -/
theorem cpm_coarse_sub_eq_outWeight_sub_interPairs [Nonempty V]
    (w : V → V → ℝ) (γ : ℝ) (P : SetPartition V) :
    cpmObjective w γ (SetPartition.coarse V) - cpmObjective w γ P =
      P.outWeight w - γ * interPairs P := by
  have hc : cpmObjective w γ (SetPartition.coarse V) =
      offDiagWeight w - γ * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    simp [cpmObjective, SetPartition.coarse, cpmBlock, blockWeightOff, offDiagWeight]
  rw [hc, cpmObjective_eq_intraWeightOff_sub]
  have hcons := P.inWeight_add_outWeight w
  have hin := P.inWeight_eq_loop_add_intraWeightOff w
  have htot := loopWeight_add_offDiagWeight w
  unfold interPairs
  linarith

/-- **Exact Coarse-Collapse Optimality Criterion (Theorem 2.1(2))**:
    $\{V\}$ maximizes Directed CPM iff $\gamma N_{\mathrm{out}}(\mathcal{P}) \le W_{\mathrm{out}}(\mathcal{P})$ for every $\mathcal{P} \in \Pi(V)$. -/
theorem cpm_coarse_optimal_iff [Nonempty V] (w : V → V → ℝ) (γ : ℝ) :
    (∀ P : SetPartition V, cpmObjective w γ P ≤ cpmObjective w γ (SetPartition.coarse V)) ↔
      (∀ P : SetPartition V, γ * interPairs P ≤ P.outWeight w) := by
  constructor
  · intro hopt P
    have hdiff := cpm_coarse_sub_eq_outWeight_sub_interPairs w γ P
    linarith [hopt P]
  · intro hbound P
    have hdiff := cpm_coarse_sub_eq_outWeight_sub_interPairs w γ P
    linarith [hbound P]

/-- **Directed CPM Comparative Statics Monotonicity (Theorem 2.1(3))**:
    If $\gamma_1 < \gamma_2$ and $\mathcal{P}_i$ maximizes $\Phi_{\mathrm{CPM}}^{\neq}(\cdot; \gamma_i)$,
    then $N_{\mathrm{in}}(\mathcal{P}_2) \le N_{\mathrm{in}}(\mathcal{P}_1)$ (and $W_{\mathrm{in}}^{\neq}(\mathcal{P}_2) \le W_{\mathrm{in}}^{\neq}(\mathcal{P}_1)$ when $\gamma_1 \ge 0$). -/
theorem cpm_comparative_statics (w : V → V → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂)
    {P₁ P₂ : SetPartition V}
    (hmax₁ : ∀ Q : SetPartition V, cpmObjective w γ₁ Q ≤ cpmObjective w γ₁ P₁)
    (hmax₂ : ∀ Q : SetPartition V, cpmObjective w γ₂ Q ≤ cpmObjective w γ₂ P₂) :
    intraPairs P₂ ≤ intraPairs P₁ ∧ (0 ≤ γ₁ → intraWeightOff w P₂ ≤ intraWeightOff w P₁) := by
  have h1 : cpmObjective w γ₁ P₂ ≤ cpmObjective w γ₁ P₁ := hmax₁ P₂
  have h2 : cpmObjective w γ₂ P₁ ≤ cpmObjective w γ₂ P₂ := hmax₂ P₁
  rw [cpmObjective_eq_intraWeightOff_sub, cpmObjective_eq_intraWeightOff_sub] at h1 h2
  have hN : intraPairs P₂ ≤ intraPairs P₁ := by nlinarith
  refine ⟨hN, fun hγ1 => ?_⟩
  nlinarith

/-- Out-strength $d_u^+ = \sum_{v \in V} w(u, v)$ and in-strength $d_v^- = \sum_{u \in V} w(u, v)$. -/
def outStrength (w : V → V → ℝ) (u : V) : ℝ := ∑ v : V, w u v
def inStrength (w : V → V → ℝ) (v : V) : ℝ := ∑ u : V, w u v

/-- Leicht-Newman Directed Modularity $Q_{\mathrm{dir}}(D, \mathcal{P})$. -/
noncomputable def directedModularity (w : V → V → ℝ) (P : SetPartition V) : ℝ :=
  let m := totalWeight w
  (1 / m) * ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C, (w u v - (outStrength w u * inStrength w v) / m)

/-- Undirected Newman-Girvan Modularity $Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P})$ of $w + w^\top$. -/
noncomputable def symmetricModularity (w : V → V → ℝ) (P : SetPartition V) : ℝ :=
  directedModularity (fun u v => w u v + w v u) P

lemma sum_outStrength_eq_block_add_cut (w : V → V → ℝ) (C : Finset V) :
    (∑ u ∈ C, outStrength w u) = blockWeight w C + cutWeight w C (univ \ C) := by
  unfold outStrength blockWeight cutWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hunion : C ∪ (univ \ C) = (univ : Finset V) := Finset.union_sdiff_of_subset (subset_univ C)
  have hdisj : Disjoint C (univ \ C) := disjoint_sdiff_self_right
  conv_lhs => rw [← hunion]
  exact Finset.sum_union hdisj

lemma sum_inStrength_eq_block_add_cut (w : V → V → ℝ) (C : Finset V) :
    (∑ v ∈ C, inStrength w v) = blockWeight w C + cutWeight w (univ \ C) C := by
  unfold inStrength blockWeight cutWeight
  have hcomm1 : (∑ u ∈ C, ∑ v ∈ C, w u v) = ∑ v ∈ C, ∑ u ∈ C, w u v := Finset.sum_comm
  have hcomm2 : (∑ u ∈ univ \ C, ∑ v ∈ C, w u v) = ∑ v ∈ C, ∑ u ∈ univ \ C, w u v := Finset.sum_comm
  rw [hcomm1, hcomm2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hunion : C ∪ (univ \ C) = (univ : Finset V) := Finset.union_sdiff_of_subset (subset_univ C)
  have hdisj : Disjoint C (univ \ C) := disjoint_sdiff_self_right
  conv_lhs => rw [← hunion]
  exact Finset.sum_union hdisj

lemma totalWeight_sym (w : V → V → ℝ) :
    totalWeight (fun u v => w u v + w v u) = 2 * totalWeight w := by
  unfold totalWeight
  have h1 : (∑ u : V, ∑ v : V, (w u v + w v u)) =
      (∑ u : V, ∑ v : V, w u v) + (∑ u : V, ∑ v : V, w v u) := by
    simp only [Finset.sum_add_distrib]
  have hcomm : (∑ u : V, ∑ v : V, w v u) = ∑ u : V, ∑ v : V, w u v := Finset.sum_comm
  linarith

/-- **Exact Net-Flux Imbalance Identity for Leicht-Newman Directed Modularity (Theorem 3.1(2))**:
    $Q_{\mathrm{dir}}(D, \mathcal{P}) = Q_{\mathrm{NG}}(D_{\mathrm{sym}}, \mathcal{P})
      + \frac{1}{4 m^2} \sum_{C \in \mathcal{P}} (W(C, V \setminus C) - W(V \setminus C, C))^2$. -/
theorem directedModularity_eq_symModularity_add_flux_sq (w : V → V → ℝ) (P : SetPartition V)
    (hm : totalWeight w ≠ 0) :
    directedModularity w P =
      symmetricModularity w P +
        (1 / (4 * (totalWeight w) ^ 2)) *
          ∑ C ∈ P.parts, (cutWeight w C (univ \ C) - cutWeight w (univ \ C) C) ^ 2 := by
  unfold symmetricModularity directedModularity
  rw [totalWeight_sym]
  set m := totalWeight w
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hblk_dir : ∀ C : Finset V,
      (∑ u ∈ C, ∑ v ∈ C, (w u v - (outStrength w u * inStrength w v) / m)) =
        blockWeight w C -
          ((blockWeight w C + cutWeight w C (univ \ C)) *
            (blockWeight w C + cutWeight w (univ \ C) C)) / m := by
    intro C
    have hsub : (∑ u ∈ C, ∑ v ∈ C, (w u v - (outStrength w u * inStrength w v) / m)) =
        blockWeight w C - (∑ u ∈ C, ∑ v ∈ C, (outStrength w u * inStrength w v) / m) := by
      unfold blockWeight
      simp only [Finset.sum_sub_distrib]
    have hprod : (∑ u ∈ C, ∑ v ∈ C, (outStrength w u * inStrength w v) / m) =
        ((∑ u ∈ C, outStrength w u) * (∑ v ∈ C, inStrength w v)) / m := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_div]
    rw [hsub, hprod, sum_outStrength_eq_block_add_cut, sum_inStrength_eq_block_add_cut]
  have hblk_sym : ∀ C : Finset V,
      (∑ u ∈ C, ∑ v ∈ C, ((w u v + w v u) -
          (outStrength (fun a b => w a b + w b a) u *
            inStrength (fun a b => w a b + w b a) v) / (2 * m))) =
        2 * blockWeight w C -
          ((2 * blockWeight w C + cutWeight w C (univ \ C) + cutWeight w (univ \ C) C) ^ 2) /
            (2 * m) := by
    intro C
    have hbw_s : blockWeight (fun a b => w a b + w b a) C = 2 * blockWeight w C := by
      unfold blockWeight
      have hs : (∑ u ∈ C, ∑ v ∈ C, (w u v + w v u)) =
          (∑ u ∈ C, ∑ v ∈ C, w u v) + (∑ u ∈ C, ∑ v ∈ C, w v u) := by
        simp only [Finset.sum_add_distrib]
      have hc : (∑ u ∈ C, ∑ v ∈ C, w v u) = ∑ u ∈ C, ∑ v ∈ C, w u v := Finset.sum_comm
      linarith
    have hcut_s1 : cutWeight (fun a b => w a b + w b a) C (univ \ C) =
        cutWeight w C (univ \ C) + cutWeight w (univ \ C) C := by
      unfold cutWeight
      have hs : (∑ u ∈ C, ∑ v ∈ univ \ C, (w u v + w v u)) =
          (∑ u ∈ C, ∑ v ∈ univ \ C, w u v) + (∑ u ∈ C, ∑ v ∈ univ \ C, w v u) := by
        simp only [Finset.sum_add_distrib]
      have hc : (∑ u ∈ C, ∑ v ∈ univ \ C, w v u) = ∑ v ∈ univ \ C, ∑ u ∈ C, w v u := Finset.sum_comm
      linarith
    have hcut_s2 : cutWeight (fun a b => w a b + w b a) (univ \ C) C =
        cutWeight w (univ \ C) C + cutWeight w C (univ \ C) := by
      unfold cutWeight
      have hs : (∑ u ∈ univ \ C, ∑ v ∈ C, (w u v + w v u)) =
          (∑ u ∈ univ \ C, ∑ v ∈ C, w u v) + (∑ u ∈ univ \ C, ∑ v ∈ C, w v u) := by
        simp only [Finset.sum_add_distrib]
      have hc : (∑ u ∈ univ \ C, ∑ v ∈ C, w v u) = ∑ v ∈ C, ∑ u ∈ univ \ C, w v u := Finset.sum_comm
      linarith
    have hsub : (∑ u ∈ C, ∑ v ∈ C, ((w u v + w v u) -
          (outStrength (fun a b => w a b + w b a) u *
            inStrength (fun a b => w a b + w b a) v) / (2 * m))) =
        blockWeight (fun a b => w a b + w b a) C -
          ((∑ u ∈ C, outStrength (fun a b => w a b + w b a) u) *
            (∑ v ∈ C, inStrength (fun a b => w a b + w b a) v)) / (2 * m) := by
      unfold blockWeight
      simp only [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_div]
    rw [hsub, sum_outStrength_eq_block_add_cut, sum_inStrength_eq_block_add_cut,
        hbw_s, hcut_s1, hcut_s2]
    ring
  simp_rw [hblk_dir, hblk_sym]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  field_simp [hm]
  ring

end SetPartitionsAndCPM

-- ============================================================================
-- Part III: Directed Acyclic Quotient & SCC Condensation Refinement
-- ============================================================================

section AcyclicQuotientAndSCC

variable {V : Type*}

/-- Positive-weight directed arc relation $u \to_w v \iff w(u, v) > 0$. -/
def arcRel (w : V → V → ℝ) (u v : V) : Prop := 0 < w u v

/-- Directed reachability (reflexive-transitive closure of positive-weight arcs). -/
def reaches (w : V → V → ℝ) (u v : V) : Prop :=
  Relation.ReflTransGen (arcRel w) u v

/-- Strongly-connected-component (mutual directed reachability) equivalence relation $\mathcal{P}_{\mathrm{SCC}}(D)$. -/
def sccSetoid (w : V → V → ℝ) : Setoid V where
  r u v := reaches w u v ∧ reaches w v u
  iseqv :=
    ⟨fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Loopless quotient digraph adjacency on equivalence classes `Quotient P`:
    $q_1 \to q_2$ iff $q_1 \ne q_2$ and some arc $w(u, v) > 0$ goes from $q_1$ to $q_2$. -/
def quotEdge (w : V → V → ℝ) (P : Setoid V) (q₁ q₂ : Quotient P) : Prop :=
  q₁ ≠ q₂ ∧ ∃ u v : V, Quotient.mk P u = q₁ ∧ Quotient.mk P v = q₂ ∧ 0 < w u v

/-- A partition `P : Setoid V` has an **acyclic quotient** $D / P$ iff $D / P$ has no
    non-empty directed cycle. -/
def IsAcyclicQuotient (w : V → V → ℝ) (P : Setoid V) : Prop :=
  ∀ q : Quotient P, ¬ Relation.TransGen (quotEdge w P) q q

lemma reaches_to_quotient {w : V → V → ℝ} (P : Setoid V) {u v : V}
    (h : reaches w u v) :
    Quotient.mk P u = Quotient.mk P v ∨
      Relation.TransGen (quotEdge w P) (Quotient.mk P u) (Quotient.mk P v) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    by_cases hqb : Quotient.mk P b = Quotient.mk P c
    · rcases ih with heq | htg
      · exact Or.inl (heq.trans hqb)
      · exact Or.inr (hqb ▸ htg)
    · have hedge : quotEdge w P (Quotient.mk P b) (Quotient.mk P c) :=
        ⟨hqb, b, c, rfl, rfl, hbc⟩
      rcases ih with heq | htg
      · exact Or.inr (heq ▸ Relation.TransGen.single hedge)
      · exact Or.inr (Relation.TransGen.tail htg hedge)

/-- **Acyclic Quotient $\implies$ SCC Refinement (Theorem 1.2(2))**:
    Every partition $\mathcal{P}$ whose quotient digraph $D / \mathcal{P}$ is acyclic satisfies
    $\mathcal{P}_{\mathrm{SCC}}(D) \le \mathcal{P}$ (every strongly connected component lies inside a single block). -/
theorem acyclicQuotient_le_scc {w : V → V → ℝ} {P : Setoid V}
    (hacyc : IsAcyclicQuotient w P) :
    sccSetoid w ≤ P := by
  intro u v huv
  have hquv : Quotient.mk P u = Quotient.mk P v := by
    by_contra hne
    have h1 : Relation.TransGen (quotEdge w P) (Quotient.mk P u) (Quotient.mk P v) := by
      rcases reaches_to_quotient P huv.1 with heq | htg
      · exact (hne heq).elim
      · exact htg
    have h2 : Relation.TransGen (quotEdge w P) (Quotient.mk P v) (Quotient.mk P u) := by
      rcases reaches_to_quotient P huv.2 with heq | htg
      · exact (hne heq.symm).elim
      · exact htg
    exact hacyc (Quotient.mk P u) (h1.trans h2)
  exact Quotient.exact hquv

/-- Order-explicit alias for `acyclicQuotient_le_scc`: $\mathrm{IsAcyclicQuotient}\; w\; P \implies \mathrm{sccSetoid}\; w \le P$. -/
theorem scc_le_of_isAcyclicQuotient {w : V → V → ℝ} {P : Setoid V}
    (hacyc : IsAcyclicQuotient w P) :
    sccSetoid w ≤ P :=
  acyclicQuotient_le_scc hacyc

lemma quotEdge_scc_reaches {w : V → V → ℝ} {x y : V}
    (h : quotEdge w (sccSetoid w) (Quotient.mk (sccSetoid w) x) (Quotient.mk (sccSetoid w) y)) :
    reaches w x y := by
  rcases h with ⟨_, u, v, hu, hv, huv⟩
  have hxu : (sccSetoid w).r u x := Quotient.exact hu
  have hvy : (sccSetoid w).r v y := Quotient.exact hv
  have huv_arc : arcRel w u v := huv
  exact hxu.2.trans ((Relation.ReflTransGen.single huv_arc).trans hvy.1)

lemma reflTransGen_quotEdge_scc_reaches {w : V → V → ℝ} {q₁ q₂ : Quotient (sccSetoid w)}
    (h : Relation.ReflTransGen (quotEdge w (sccSetoid w)) q₁ q₂) :
    ∀ x y : V, Quotient.mk (sccSetoid w) x = q₁ → Quotient.mk (sccSetoid w) y = q₂ →
      reaches w x y := by
  induction h with
  | refl =>
    intro x y hx hy
    have hxy : (sccSetoid w).r x y := Quotient.exact (hx.trans hy.symm)
    exact hxy.1
  | @tail b c _ hbc ih =>
    intro x y hx hy
    rcases Quotient.exists_rep b with ⟨z, rfl⟩
    subst hy
    have hxz : reaches w x z := ih x z hx rfl
    have hzy : reaches w z y := quotEdge_scc_reaches hbc
    exact hxz.trans hzy

lemma transGen_first_step {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ c : α, r a c ∧ Relation.ReflTransGen r c b := by
  induction h with
  | single hac => exact ⟨_, hac, Relation.ReflTransGen.refl⟩
  | tail _ hdb ih =>
    rcases ih with ⟨c, hac, hcd⟩
    exact ⟨c, hac, hcd.tail hdb⟩

/-- **Condensation Acyclicity (Theorem 1.2(2))**:
    The SCC quotient digraph $D / \mathcal{P}_{\mathrm{SCC}}(D)$ is itself acyclic, so
    $\mathcal{P}_{\mathrm{SCC}}(D)$ is the unique $\le$-minimum acyclic-quotient partition of $D$. -/
theorem isAcyclicQuotient_scc (w : V → V → ℝ) :
    IsAcyclicQuotient w (sccSetoid w) := by
  intro q hcycle
  rcases transGen_first_step hcycle with ⟨q_mid, hedge, hrest⟩
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  rcases Quotient.exists_rep q_mid with ⟨y, rfl⟩
  have hxy : reaches w x y := quotEdge_scc_reaches hedge
  have hyx : reaches w y x := reflTransGen_quotEdge_scc_reaches hrest y x rfl rfl
  have heq : Quotient.mk (sccSetoid w) x = Quotient.mk (sccSetoid w) y :=
    Quotient.sound ⟨hxy, hyx⟩
  exact hedge.1 heq

/-- **Strict Containment Counterexample (Theorem 1.2(3))**:
    On the 3-vertex directed path $0 \to 1 \to 2$ (`Fin 3`), the non-convex coarsening
    $\mathcal{P} = \{\{0, 2\}, \{1\}\}$ satisfies $\mathcal{P}_{\mathrm{SCC}}(D) \le \mathcal{P}$
    yet its quotient $D / \mathcal{P}$ contains a directed 2-cycle. -/
theorem scc_le_not_implies_acyclicQuotient :
    ∃ (w : Fin 3 → Fin 3 → ℝ) (P : Setoid (Fin 3)),
      (∀ u v, 0 ≤ w u v) ∧ sccSetoid w ≤ P ∧ ¬ IsAcyclicQuotient w P := by
  let w : Fin 3 → Fin 3 → ℝ := fun u v =>
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0
  let P : Setoid (Fin 3) :=
    { r := fun u v => (u = 1 ↔ v = 1)
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  refine ⟨w, P, ?_, ?_, ?_⟩
  · intro u v
    dsimp [w]
    split_ifs <;> norm_num
  · have hmono : ∀ {u v : Fin 3}, reaches w u v → u.val ≤ v.val := by
      intro u v hr
      induction hr with
      | refl => exact le_rfl
      | @tail b c _ hbc ih =>
        have hstep : b.val ≤ c.val := by
          unfold arcRel at hbc
          dsimp [w] at hbc
          split_ifs at hbc with hcases
          · rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          · linarith
        exact le_trans ih hstep
    intro u v huv
    have heq : u = v := Fin.ext (Nat.le_antisymm (hmono huv.1) (hmono huv.2))
    rw [heq]
  · intro hacyc
    let q0 : Quotient P := Quotient.mk P 0
    let q1 : Quotient P := Quotient.mk P 1
    have hne01 : q0 ≠ q1 := by
      intro hEq
      have hrel : P.r 0 1 := Quotient.exact hEq
      have h01 : (0 : Fin 3) = 1 := hrel.mpr rfl
      exact absurd h01 (by decide)
    have h02 : Quotient.mk P 2 = q0 := by
      apply Quotient.sound
      show ((2 : Fin 3) = 1 ↔ (0 : Fin 3) = 1)
      decide
    have e01 : quotEdge w P q0 q1 := by
      refine ⟨hne01, 0, 1, rfl, rfl, ?_⟩
      dsimp [w]; norm_num
    have e10 : quotEdge w P q1 q0 := by
      refine ⟨hne01.symm, 1, 2, rfl, h02, ?_⟩
      dsimp [w]; norm_num
    exact hacyc q0 ((Relation.TransGen.single e01).tail e10)

end AcyclicQuotientAndSCC

end MO84305.StructuralTheorems
