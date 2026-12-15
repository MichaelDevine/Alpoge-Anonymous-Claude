import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

open Equiv

variable {d : ℕ}

private lemma core_arithmetic_eq_lem_4898 {π : Perm (Fin d)} {φ φ' : MulAut (CoreArithmeticNs212 d)} (h : ConvexMeasureNs256 π φ) (h' : ConvexMeasureNs256 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

private lemma core_arithmetic_lt_lem_788 : ConvexMeasureNs256 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]

private lemma core_arithmetic_lt_lem_324 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (coeff_ne_zero_of_val_lem : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem core_arithmetic_exists_lem_602 : IsCoreArithmeticEqPred2562 := by
  intro h_step_hyp_42452 h_step_hyp_51360 h_step_hyp_26658 d
  have hex : ∀ π : Perm (Fin d), ∃ φ : MulAut (CoreArithmeticNs212 d), ConvexMeasureNs256 π φ ∧ (∀ g, coreArithmeticDef_330 (φ g) = coreArithmeticDef_330 g) ∧
      ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
        φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding) := by
    refine h_step_hyp_26658 d _ ⟨1, core_arithmetic_lt_lem_788, fun g => rfl, fun P _ => ?_⟩ ?_
    · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
        ext x
        simp only [Finset.mem_map_equiv]
        exact Iff.rfl
      rw [hP]
      rfl
    · rintro π a b hab hlt ⟨ψ, hψ, h_tendsto_hyp_114, h_step_hyp_39234⟩
      obtain ⟨φ, hφ⟩ := (h_step_hyp_42452 d a b).1 hab
      refine ⟨φ * ψ, ((h_step_hyp_42452 d a b).2 φ hφ).2 π ψ hlt hψ, fun g => ?_, fun P hP => ?_⟩
      · rw [MulAut.mul_apply, h_step_hyp_51360 d a b φ hφ, h_tendsto_hyp_114]
      · have h_val_lt_hyp_6 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
          refine core_arithmetic_lt_lem_324 hab (hP p hp q hq hqp) ?_
          rintro ⟨h1, h2⟩
          have e1 : q = π⁻¹ b := by rw [← h1]; simp
          have e2 : p = π⁻¹ a := by rw [← h2]; simp
          rw [e1, e2] at hqp
          exact lt_asymm hqp hlt
        have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
          intro hb
          rw [Finset.mem_map_equiv] at hb ⊢
          by_contra ha
          have := hP _ hb _ ha hlt
          simp [Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
        rw [MulAut.mul_apply, h_step_hyp_39234 P h_val_lt_hyp_6, ((h_step_hyp_42452 d a b).2 φ hφ).1 _ hba, Finset.map_map]
        rfl
  choose lift hlift h_lin_indep_hyp_34 h_step_hyp_3962 using hex
  refine ⟨lift, ?_, h_lin_indep_hyp_34, h_step_hyp_3962⟩
  have key : ∀ π' : Perm (Fin d), ∀ π, IsCoreArithmeticLtPred52 π π' → ∀ ψ, ConvexMeasureNs256 π ψ → ConvexMeasureNs256 (π' * π) (lift π' * ψ) := by
    refine h_step_hyp_26658 d (fun π' => ∀ π, IsCoreArithmeticLtPred52 π π' → ∀ ψ, ConvexMeasureNs256 π ψ → ConvexMeasureNs256 (π' * π) (lift π' * ψ)) ?_ ?_
    · intro π _ ψ hψ
      rw [core_arithmetic_eq_lem_4898 (hlift 1) core_arithmetic_lt_lem_788]
      simpa using hψ
    · rintro π' a b hab hlt IH π matrix_linear_le_lem_250 ψ hψ
      obtain ⟨φ, hφ⟩ := (h_step_hyp_42452 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        core_arithmetic_eq_lem_4898 (hlift _) (((h_step_hyp_42452 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_step_hyp_11686 : IsCoreArithmeticLtPred52 π π' := fun p q hpq hinv => by
        refine core_arithmetic_lt_lem_324 hab (by simpa [Perm.mul_apply] using matrix_linear_le_lem_250 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := matrix_linear_le_lem_250 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((h_step_hyp_42452 d a b).2 φ hφ).2 _ _ hlt' (IH π h_step_hyp_11686 ψ hψ)
  intro π π' h
  exact core_arithmetic_eq_lem_4898 (hlift _) (key π' π h (lift π) (hlift π))

end Arithmetic2.MilnorWood.Order
