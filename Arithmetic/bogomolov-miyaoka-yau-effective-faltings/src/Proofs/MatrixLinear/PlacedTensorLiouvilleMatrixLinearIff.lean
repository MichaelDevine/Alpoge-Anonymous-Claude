module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure1588
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZero

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M)

theorem matrix_linear_iff_lem_1234 {N : ConvexMeasureNs826.{0} K} {𝔞 : MatrixLinearNs1896 N} {𝔟 : MatrixLinearNs1896 M} (h : ∀ e, matrixLinearDef_900 (𝔞.b e) = matrixLinearDef_900 (𝔟.b e)) :
    𝔞.artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ (𝔞.ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128) ∧ 𝔞.matrix_linear_le_lem_12 = 𝔟.matrix_linear_le_lem_12 := by
  simp only [MatrixLinearNs1896.ConvexMeasureNs128, MatrixLinearNs1896.matrix_linear_le_lem_12, MatrixLinearNs1896.artinGaloisDef_56, h, and_self]

theorem tendsto_abs_eq_lem (q : ℕ) : Tendsto (fun e => matrixLinearDef_900 (𝔟.b (e + q)) - matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 (q * 𝔟.artinGaloisDef_56)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_ne_zero_lem_10.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.artinGaloisDef_56]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def det_eq_of_coeff_lem (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem mono_eq_lem_32 (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [coeff_eq_lem_106 q e, ← core_arithmetic_eq_of_nat_deg_lem_2 (e' := e + 1) (by simp), ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact matrix_le_lem_6 _ (core_arithmetic_le_of_nat_deg_lem_2 𝔟.sat.mul fun j hj => by simp; omega)

theorem nat_deg_le_lem_12 (p : K[X]) (e q : ℕ) : (𝔟.b e).map (matrixCoeffDef_6 p e q) ≤ det_eq_of_coeff_lem 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← core_arithmetic_eq_of_nat_deg_lem_2 le_rfl q, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (core_arithmetic_le_of_nat_deg_lem_2 𝔟.sat.mul fun j hj => by omega)

theorem matrix_linear_eq_lem_6902 (q : ℕ) : matrixLinearDef_900 (det_eq_of_coeff_lem 𝔟 q) = q * 𝔟.artinGaloisDef_56 := by
  have h := (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (L := M.Sub (Fin q)) (mono_eq_lem_32 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_abs_eq_lem 𝔟 q)
  rw [matrix_linear_eq_of_matrix_lem_210 (nat_deg_le_lem_60 q e) (core_arithmetic_eq_lem_11728 q e) (𝔟.b (e + q)),
    (CoreArithmeticNs426.mvpoly_poly_coeff_exists_lem 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem matrix_linear_le_lem_2398 {q q' : ℕ} (h : q ≤ q') : (det_eq_of_coeff_lem 𝔟 q').map (trunc K q q') = det_eq_of_coeff_lem 𝔟 q := by
  simp only [det_eq_of_coeff_lem, matrix_linear_eq_of_matrix_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_16334 h]

theorem matrix_linear_le_lem_468 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (det_eq_of_coeff_lem 𝔟 q).map (matrixCoeffDef_6 (r * X ^ i) q n) ≤ det_eq_of_coeff_lem 𝔟 n := by
  simp only [det_eq_of_coeff_lem, matrix_linear_eq_of_matrix_lem_12, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_7292 r hn]
  exact iSup_le fun e => nat_deg_le_lem_12 𝔟 _ e n

theorem matrix_linear_le_lem_1448 (r : K[X]) (q : ℕ) : (det_eq_of_coeff_lem 𝔟 q).map (matrixCoeffDef_6 r q q) ≤ det_eq_of_coeff_lem 𝔟 q := by
  simpa using matrix_linear_le_lem_468 𝔟 r (i := 0) (le_refl q)

theorem matrix_linear_eq_lem_11866 (q i : ℕ) : (det_eq_of_coeff_lem 𝔟 (q + i)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (X ^ i) q (q + i)) = det_eq_of_coeff_lem 𝔟 q := by
  refine (matrix_linear_eq_lem_3872 (matrix_iff_lem_18.1 ?_) ?_).symm
  · simpa using matrix_linear_le_lem_468 𝔟 1 (le_refl (q + i))
  · have h := matrix_linear_eq_of_matrix_lem_210 (nat_deg_le_lem_60 i q) (core_arithmetic_eq_lem_11728 i q) (det_eq_of_coeff_lem 𝔟 (q + i))
    rw [matrix_linear_le_lem_2398 𝔟 (Nat.le_add_left i q), matrix_linear_eq_lem_6902, matrix_linear_eq_lem_6902, Nat.cast_add] at h
    rw [matrix_linear_eq_lem_6902]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrix_eq_lem_1844 (e : ℕ) : (matrixDef_736 g e)⁻¹ = matrixDef_736 g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← polynomial_rings_eq_of_matrix_lem_104, Matrix.mul_nonsing_inv g hg.isUnit, matrix_det_coeff_ne_zero_lem])

theorem matrix_linear_eq_lem_1532 {e : ℕ} (A : M.Sub (Fin e)) : A.tensorLiouvilleDef_10 (matrixDef_736 g e) = A.map (matrixDef_736 g⁻¹ e) := by
  rw [matrix_linear_eq_of_matrix_det_lem_8 (det_ne_zero_of_matrix_lem_50 hg e), matrix_eq_lem_1844 hg]

theorem matrix_eq_lem_1876 : ConvexMeasureNs1988.IsSaturated fun e => (𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e) := by
  simp only [matrix_linear_eq_lem_1532 hg]
  simpa using 𝔟.sat.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def artin_galois_eq_lem_7100 : MatrixLinearNs1896 M := ⟨_, matrix_eq_lem_1876 𝔟 hg⟩

theorem exp_norm_sum_eq_lem (q : ℕ) : 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q = det_eq_of_coeff_lem (artin_galois_eq_lem_7100 𝔟 hg) q := rfl

theorem matrix_linear_eq_lem_9402 : (artin_galois_eq_lem_7100 𝔟 hg).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 :=
  (matrix_linear_iff_lem_1234 fun e => (core_arithmetic_prop_of_matrix_lem_88 (matrix_det_ne_zero_lem_46 (det_ne_zero_of_matrix_lem_50 hg e)) _).symm.trans
    (congrArg matrixLinearDef_900 (matrix_linear_eq_of_matrix_det_lem_78 (det_ne_zero_of_matrix_lem_50 hg e) _))).1

theorem convex_measure_eq_lem_3672 (q : ℕ) : matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) = q * 𝔟.artinGaloisDef_56 := by rw [exp_norm_sum_eq_lem 𝔟 hg, matrix_linear_eq_lem_6902, matrix_linear_eq_lem_9402]

theorem matrix_linear_eq_lem_3108 (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrixMatrixDef_86 g q e) = (A.tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K q e) := by
  rw [matrix_linear_eq_of_matrix_det_lem_8 (det_ne_zero_of_matrix_lem_50 hg e), CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrixMatrixDef_86]

omit hg in
theorem det_eq_zero_lem_6 (e : ℕ) : matrixDef_770 (matrixMatrixDef_62 g) e * matrixDef_736 g e = g.det ^ (e - 1) • (artinGaloisDef_50 K 1 0 * trunc K 1 e) := by
  rw [polynomial_rings_eq_of_matrix_lem_176]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [matrixDef_770, matrixMatrixDef_62, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, artinGaloisDef_50, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem convex_measure_le_lem_962 : (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g 1).map (artinGaloisDef_50 K 1 0) = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
  rw [MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10, matrix_linear_eq_of_matrix_lem_12]
  refine iSup_congr fun e => ?_
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_of_matrix_lem_842 (hg.isUnit.pow (e - 1)), ← det_eq_zero_lem_6, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46,
    matrix_linear_eq_of_matrix_det_lem_78 (det_ne_zero_of_matrix_lem_50 hg e)]

omit hg in
theorem matrix_linear_le_of_matrix_lem_80 {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (sum_eq_of_has_deriv_lem fun _ => S).map t ≤ sum_eq_of_has_deriv_lem fun _ => S := by
  have h : ∀ n, (sum_eq_of_has_deriv_lem fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    submodule_iff_lem_212 fun x => (matrix_linear_iff_lem_502 _ x).trans submodule_iff_lem_6.symm
  rw [h, h]
  exact sum_le_of_matrix_lem_28 t S

theorem convex_measure_eq_of_matrix_det_lem_18 (S : M.Sub Unit) (q : ℕ) : (MatrixLinearNs1896.const S).mvpoly_poly_ideal_eq_zero_lem_10 g q = sum_eq_of_has_deriv_lem fun _ => S := by
  refine matrix_linear_eq_lem_3872 (iSup_le fun e => ?_) ?_
  · rw [← matrix_linear_eq_lem_3108 hg]
    exact matrix_linear_le_of_matrix_lem_80 _ S
  · simp [sum_eq_lem_2432, convex_measure_eq_lem_3672 _ hg, MatrixLinearNs1896.convex_measure_eq_zero_lem_842]

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
