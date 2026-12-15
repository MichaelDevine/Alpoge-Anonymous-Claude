import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffDvd

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CombinatoricsGraphNs706

variable {F : Type} [Field F] [NumberField F]

theorem matrix_inj_lt_lem_4 {R : Type} [CommRing R] (s : R) : matrixDef_488 s * matrixDef_488 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_488, Matrix.mul_apply, Fin.sum_univ_two]

theorem inj_prop_lem_108 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (matrixDef_736 (matrixDef_488 s) e).mulVec := by
  have h : matrixDef_736 (matrixDef_488 (-s)) e * matrixDef_736 (matrixDef_488 s) e = 1 := by
    rw [← polynomial_rings_eq_of_matrix_lem_104, matrix_inj_lt_lem_4, matrix_det_coeff_ne_zero_lem]
  intro v w hvw
  have := congrArg (matrixDef_736 (matrixDef_488 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem combinatorics_graph_le_lem_2412 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_le_lem_880 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    logHeightFinrankDef_2 (matrixDef_736 (matrixDef_488 s) e k i) ≤ e * (Real.log 2 + logHeightFinrankDef_2 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have h_step_hyp_1538 : matrixDef_736 (matrixDef_488 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    CoreArithmeticNs1568.matrix_linear_eq_lem_1254 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have deriv_coeff_nat_deg_le_lem_6 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((matrixDef_736 (matrixDef_488 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [h_step_hyp_1538]
    refine (combinatorics_graph_le_lem_2412 s _ _ _).trans ?_
    exact mul_le_mul hch deriv_coeff_nat_deg_le_lem_6 (pow_nonneg (house_nonneg _) _) (by positivity)
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diff_on_diff_exists_lem_8
  unfold logHeightFinrankDef_2
  rw [← hm]
  linarith

end CombinatoricsGraphNs706

theorem combinatorics_graph_eq_lem_3928 : CombinatoricsGraphNs706 := by
  intro A s e S hS
  have h := A.dg.matrix_inj_fld (matrixDef_736 (matrixDef_488 s) e) S (e * (Real.log 2 + logHeightFinrankDef_2 s)) hS
    (CombinatoricsGraphNs706.inj_prop_lem_108 s e) (CombinatoricsGraphNs706.log_le_lem_880 s e)
  rwa [Fintype.card_fin] at h

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
