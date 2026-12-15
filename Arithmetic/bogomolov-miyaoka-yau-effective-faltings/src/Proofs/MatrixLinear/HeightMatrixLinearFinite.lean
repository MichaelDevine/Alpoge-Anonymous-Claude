import Proofs.MatrixLinear.HeightDiffDerivSum

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module
open scoped NNReal

namespace MatrixLinearNs358

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem matrix_linear_finite_of_submodule_lem_8 {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {W : Submodule Ω V} (h : MatrixLinearLocalNs ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, he, -⟩ := h
  subst he
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem artin_galois_prop_lem_1338 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L t) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V))) = matrixLinearDef_900 (b.1 1) := by
    intro b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [convex_measure_eq_lem_7024]
  simp only [submoduleDef_78, core_arithmetic_eq_lem_15176]
  exact ((hA.mean L Ω t hB).product 1 one_ne_zero).2

end MatrixLinearNs358

theorem matrix_linear_eq_lem_9250 : IsMatrixLinearEqPred1414 := by
  intro hA L Ω _ _ _ t hB V _ _ ν W a hW
  have hD := hA.degree L Ω t hB V V V
  have := MatrixLinearNs358.matrix_linear_finite_of_submodule_lem_8 hW
  refine ⟨MatrixLinearNs358.artin_galois_prop_lem_1338 hA hB ν, fun a' ha h U hU => ?_, fun W' hW' hr h hd U hU => ?_,
    fun v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 U hU => ?_⟩
  · have h1 := h U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h2)]
  · have : FiniteDimensional Ω W' := Submodule.finiteDimensional_of_le hW'
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have hrR : (finrank Ω W : ℝ) = finrank Ω W' + 1 := by exact_mod_cast hr
    by_cases hUW : U ≤ W'
    · have h1 := h U hUW
      rw [hrR]
      linarith
    · have hsup : U ⊔ W' = W := by
        apply Submodule.eq_of_le_of_finrank_eq (sup_le hU hW')
        have hlt : W' < U ⊔ W' := lt_of_le_of_ne le_sup_right fun h => hUW (by rw [h]; exact le_sup_left)
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hU hW')
        omega
      have hsub := hD.core_arithmetic_le_of_matrix_lem_32 ν U W' (by rw [hsup]; exact hW)
      rw [hsup] at hsub
      have h1 := h (U ⊓ W') inf_le_right
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U W'
      rw [hsup] at hdim
      have h_finrank_submodule_eq_hyp : (finrank Ω W : ℝ) + finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω U + finrank Ω W' := by
        exact_mod_cast hdim
      have h3 : (finrank Ω W' : ℝ) - finrank Ω (U ⊓ W' : Submodule Ω V) = finrank Ω W - finrank Ω U := by
        linarith
      rw [h3] at h1
      linarith
  · have hl := (hD.line ν W v hW core_arithmetic_eq_lem_15176 abs_sum_le_lem_246).2
    have h1 : finrank Ω (Ω ∙ v) = 1 := finrank_span_singleton abs_sum_le_lem_246
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    have h2 := Submodule.finrank_mono hU
    rw [h1] at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
    · have h_le_hyp_6554 : U = ⊥ := Submodule.finrank_eq_zero.1 h0
      subst h_le_hyp_6554
      rw [h1, h0, MatrixLinearNs358.artin_galois_prop_lem_1338 hA hB ν, hl]
      simp
    · have val_fld_4958 : U = Ω ∙ v := Submodule.eq_of_le_of_finrank_eq hU (by rw [h0, h1])
      subst val_fld_4958
      simp

end Arithmetic2.CoreArithmeticNs3662.Height
