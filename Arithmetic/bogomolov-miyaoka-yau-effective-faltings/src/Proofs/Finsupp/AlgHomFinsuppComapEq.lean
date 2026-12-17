import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace AlgHomFinsuppNs

private theorem aux_eq_lem_7494 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : aux_sym_9762 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem finsupp_eq_lem_38 {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_9762 k F)
    (n : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single P n : AuxNs84 k F) = n := by
  simp [AuxNs84.aux_sym_377, Finsupp.sum_single_index]

end AlgHomFinsuppNs

open AlgHomFinsuppNs in
theorem aux_lem_2350 : finrankDef_48 → auxDef_6208 → auxDef_10173 := by
  intro h_step_6363 aux_sym_10283 h_step_14446 _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' h_step_14043
  have := hC
  have := hC'
  have : Nonempty (aux_sym_9762 k F) := by
    have := aux_sym_10283 k F
    infer_instance
  obtain P := Classical.arbitrary (aux_sym_9762 k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' h_step_14043).2 P
  set n : ℤ := ((2 * aux_sym_2928 k F + 2 * aux_sym_2928 k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : aux_sym_9762 k F) (Q' : aux_sym_9762 k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : AuxNs84 k' F') Q' = (Finsupp.single P n : AuxNs84 k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (aux_eq_lem_7494 (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : aux_sym_9762 k' F', (∀ Q : aux_sym_9762 k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : AuxNs84 k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have h_step_12015 := h_step_14446 k F k' F' hC hC' h_step_14043 _ _ h1 h2
  have hF := h_step_6363 k F (Finsupp.single P n) (by rw [finsupp_eq_lem_38]; omega)
  have hF' := h_step_6363 k' F' (Finsupp.single P' n) (by rw [finsupp_eq_lem_38]; omega)
  rw [finsupp_eq_lem_38] at hF hF'
  rw [h_step_12015] at hF'
  omega

end aux_sym_5167.AuxNs6291
