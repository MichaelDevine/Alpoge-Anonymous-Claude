import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.MatrixLinear.MNormLePred22
import Proofs.CoreArithmetic.PCoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs1244
open MatrixLinearNs2372 Matrix Complex
open MatrixLinearNs2372.MatrixLinearNs1428 (matrixLinearDef_320)
open CoreArithmeticNs1418.P (MatrixLinearNs774 complexAnalyticDef_58)
open OptimalSubvarieties (tau_2 submoduleDef_176)
variable {g r : ℕ}

theorem term {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) {u a b : MatrixLinearNs774 (g + r)} {x y y' : MatrixLinearNs774 g} {m : MatrixLinearNs774 r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ IsFinrankHasSumSumExistsPred T *ᵥ m / 2) *
      (complexAnalyticDef_58 ((2 * Real.pi * I) • submoduleDef_176 T *ᵥ m) x * ex (x ⬝ᵥ tau_2 T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [complexAnalyticDef_58, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, tau_2, submoduleDef_176, IsFinrankHasSumSumExistsPred,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : CoreArithmeticNs1244 := by
  intro g r M T k h
  rw [CoreArithmeticNs1418.P.M.matrix_linear_eq_of_sum_lem_68, ← tsum_mul_left, CoreArithmeticNs1418.P.matrix_eq_lem_2478 (show (tau_2 T)ᵀ = tau_2 T from h.submatrix _), OptimalSubvarieties.co, OptimalSubvarieties.matrix_linear_ne_zero_lem_22]
  refine tsum_congr fun n => ?_
  dsimp only [matrixLinearDef_320]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [matrix_linear_eq_lem_120]
    · simp only [matrix_linear_eq_lem_120, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end ArtinGaloisNs298.C.CoreArithmeticNs1244
