import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_1088 : IsArtinGaloisEqPred1266 := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have core_arithmetic_eq_lem_15176 : ∀ b : ArtinGaloisDefsNs6 L t, convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [convex_measure_eq_lem_7024]
    have h1 : submoduleDef_78 ν U = 0 := by
      simp only [submoduleDef_78, core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_146]
      exact hM.val_fld_2324.mvpoly_poly_eq_lem_20
    linarith
  have coeff_ne_zero_of_val_lem : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have h_finrank_lt_hyp_28 : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < submoduleDef_78 ν U / finrank Ω U := div_pos hpos h_finrank_lt_hyp_28
  obtain ⟨v, hvU, abs_sum_le_lem_246, h_eq_hyp_6104⟩ := hD.small ν U (submoduleDef_78 ν U / finrank Ω U / 2) hA coeff_ne_zero_of_val_lem (by linarith)
  obtain ⟨h_step_hyp_62476, -⟩ := hD.line ν U v hA hvU abs_sum_le_lem_246
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => matrixLinearDef_900 (ν b v)) h_step_hyp_62476 (by unfold submoduleDef_186 at h_eq_hyp_6104; linarith)
  refine ⟨a • v, smul_ne_zero ha0 abs_sum_le_lem_246, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [matrix_linear_eq_zero_lem_1018 (hA.1 b) a hvU]
  have key : 0 ≤ matrixLinearDef_900 (b.1 a) + matrixLinearDef_900 (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← artin_galois_le_lem_1172 ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [matrixLinearDef_900] at key
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
