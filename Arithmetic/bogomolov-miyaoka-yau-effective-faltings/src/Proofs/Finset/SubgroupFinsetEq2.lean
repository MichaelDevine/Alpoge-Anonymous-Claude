import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open _root_.aux_sym_5167.aux_sym_7962.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private lemma aux_eq_lem_5709 (hW : cardDef_3) {ε ε' : Fin (d + 2) → Sym2 V}
    (φ : MulAut (Order.aux_sym_348 (d + 2)))
    (h : ∀ v i, auxDef_106 ε v (φ (gen i)) = auxDef_106 ε' v (φ (gen i))) (v : V) (g : Order.aux_sym_348 (d + 2)) :
    auxDef_106 ε v g = auxDef_106 ε' v g := by
  have hmul : ∀ (η : Fin (d + 2) → Sym2 V) w (x y : Order.aux_sym_348 (d + 2)),
      auxDef_106 η w (x * y) = auxDef_106 η (auxDef_106 η w x) y := fun η w x y => (((hW d V η w).2.2.2.2 x).1 y).1
  have aux_sym_3753 : ∀ (η : Fin (d + 2) → Sym2 V) w, auxDef_106 η w 1 = w := fun η w => (hW d V η w).2.1
  have hx : φ.symm g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := _))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  rw [← φ.apply_symm_apply g]
  generalize φ.symm g = x at hx ⊢
  revert v
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun v => h v i
  | one => intro v; rw [map_one, aux_sym_3753, aux_sym_3753]
  | mul x y _ _ hx hy => intro v; rw [map_mul, hmul, hmul, hx v, hy]
  | inv x _ hx =>
    intro v
    rw [map_inv]
    calc auxDef_106 ε v (φ x)⁻¹ = auxDef_106 ε' (auxDef_106 ε' (auxDef_106 ε v (φ x)⁻¹) (φ x)) (φ x)⁻¹ := by
          rw [← hmul, mul_inv_cancel, aux_sym_3753]
      _ = auxDef_106 ε' v (φ x)⁻¹ := by rw [← hx, ← hmul, inv_mul_cancel, aux_sym_3753]

theorem aux_lem_14033 : auxDef_13901 := by
  intro h_step_37475 h_step_23585 hW hC hSC d V _ _ ε π φ ε' hφ hε h_step_29316
  have key : ∀ π : Perm (Fin (d + 2)), ∃ ψ ε'', AuxNs1031 π ψ ∧ (∀ i, ¬(ε'' i).IsDiag) ∧
      aux_sym_9908 ψ ε ε'' := by
    refine h_step_23585 (d + 2) _ ⟨1, ε, ?_, hε, (hC d V ε).1⟩ ?_
    · intro p
      have : ({q | (1 : Perm (Fin (d + 2))) p < q ∧ (1 : Perm (Fin (d + 2)))⁻¹ q < p} :
          Finset (Fin (d + 2))) = ∅ := by
        ext q; simp only [Perm.coe_one, id_eq, inv_one, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false, not_and, not_lt]
        exact fun h => h.le
      rw [this]
      simp [aux_sym_160, aux_sym_133]
    · rintro π a b hab hlt ⟨ψ, ε'', hψ, hnd, h_step_6688⟩
      obtain ⟨σ, hσ⟩ := (h_step_37475 (d + 2) a b).1 hab
      have aux_sym_8036 : a ≠ b := by intro h; rw [h] at hab; omega
      refine ⟨σ * ψ, Function.update (Function.update ε'' b (ε'' a)) a ((ε'' b).map (aux_sym_159 (ε'' a))),
        ((h_step_37475 (d + 2) a b).2 σ hσ).2 π ψ hlt hψ, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self, Sym2.isDiag_map (aux_sym_159 (ε'' i)).injective]
          exact hnd b
        · by_cases hib : i = b
          · subst hib
            rw [Function.update_of_ne hia, Function.update_self]
            exact hnd a
          · rw [Function.update_of_ne hia, Function.update_of_ne hib]
            exact hnd i
      · refine ((hC d V ε).2.1 ψ ε'' h_step_6688).2.1 σ _ (hSC d V ε'' a b σ _ hσ ?_ ?_ ?_)
        · rw [Function.update_of_ne aux_sym_8036.symm, Function.update_self]
        · rw [Function.update_self]
        · intro i hia hib
          rw [Function.update_of_ne hia, Function.update_of_ne hib]
  obtain ⟨ψ, ε'', hψ, hnd, h_step_6688⟩ := key π
  have hφψ : φ = ψ := by
    apply MulEquiv.toMonoidHom_injective
    apply PresentedGroup.ext
    intro p
    change φ (gen p) = ψ (gen p)
    rw [hφ p, hψ p]
  subst hφψ
  have h_step_13132 : ∀ v g, auxDef_106 ε' v g = auxDef_106 ε'' v g := by
    refine aux_eq_lem_5709 hW φ fun v i => ?_
    rw [h_step_29316 v i, (h_step_6688.2 v (gen i)).1, ((hW d V ε v).2.2.2.1 i).1]
  have h_step_39582 : ∀ i, aux_sym_159 (ε' i) = aux_sym_159 (ε'' i) := by
    intro i; ext v
    rw [← ((hW d V ε' v).2.2.2.1 i).1, ← ((hW d V ε'' v).2.2.2.1 i).1, h_step_13132]
  rw [(hC d V ε'').2.2 ε' hnd h_step_39582]
  exact h_step_6688

end aux_sym_5167.aux_sym_7962.AuxNs102
