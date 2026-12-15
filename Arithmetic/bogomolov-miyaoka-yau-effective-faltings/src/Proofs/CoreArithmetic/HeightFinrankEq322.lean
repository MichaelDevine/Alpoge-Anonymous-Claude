import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module

namespace CoreArithmeticNs1152

theorem finrank_eq_lem_322 (hL : LinearRecurrenceNs64) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    (X : Frame Ω F) (hg : 2 ≤ genus Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((genus Ω F : ℝ) - 1) := by
  have hK := hL.val_fld_2456 Ω F X
  have IsPolyCoeffNatDegLePred6 : (c • X.K + 0).deg_ne_lem = c * (2 * (genus Ω F : ℤ) - 2) := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hK]
  have hlt : 2 * (genus Ω F : ℤ) - 2 < (c • X.K + 0).deg_ne_lem := by
    rw [IsPolyCoeffNatDegLePred6]
    have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.val_fld_3828 Ω F (c • X.K + 0) hlt
  rw [IsPolyCoeffNatDegLePred6] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (genus Ω F : ℤ) - 2) + 1 - genus Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end CoreArithmeticNs1152

theorem core_arithmetic_eq_lem_1364 : IsMatrixLinearEqPred1182 := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := CoreArithmeticNs1152.finrank_eq_lem_322 hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ genus Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have coeff_ne_zero_of_val_lem : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨combinatoricsGraphDef_90, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 combinatoricsGraphDef_90 coeff_ne_zero_of_val_lem one_pos
  refine ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  linarith

end Arithmetic2.CoreArithmeticNs3662.Height
