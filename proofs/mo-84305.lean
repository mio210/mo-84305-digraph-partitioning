import OMAStatements.S_mo_84305
-- Credit: @mio210
open OMA.S_mo_84305
theorem OMA.solution : type_of% @OMA.S_mo_84305.main := by
  intro _ _ _ E
  have k : ∀ (P : Setoid _) [DecidableRel P.r], (inside E P = E.card ∧ outside E P = 0) ↔ partition E ≤ P := fun P _ => by
    simp [inside, outside, Finset.card_filter_eq_iff]
    refine ⟨fun h x y ⟨w⟩ => w.rec (P.refl _) fun a _ i => P.trans (a.2.elim (h _ _) fun m => P.symm (h _ _ m)) i,
      fun h x y e => (eq_or_ne x y).elim (· ▸ P.refl _) fun n => h ⟨.cons ⟨n, .inl e⟩ .nil⟩⟩
  have p := (k _).2 le_rfl
  exact ⟨p.1, p.2, k⟩
