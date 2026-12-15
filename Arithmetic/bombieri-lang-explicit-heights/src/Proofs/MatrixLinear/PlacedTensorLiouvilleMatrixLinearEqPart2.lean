module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearIff
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum10
import Proofs.PolynomialRings.MatrixLinearOneNsCoeffEq6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs2876
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem matrix_linear_eq_lem_10012 {U U' h_step_hyp_4496 : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ h_step_hyp_4496 (i + j)) (e e' n : ℕ) :
    ((sum_eq_of_has_deriv_lem fun i : Fin e => U i).convexMeasureDef_624 (sum_eq_of_has_deriv_lem fun j : Fin e' => U' j)).map (sumDef_10 K e e' n) ≤
      sum_eq_of_has_deriv_lem fun r : Fin n => h_step_hyp_4496 r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := matrix_linear_iff_lem_1110.1 hx
  refine (matrix_linear_iff_lem_502 _ _).2 fun r => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W (sumDef_10 K e e' n) x r) = ∑ q, sumDef_10 K e e' n r q • fun _ : Unit => x q := by
    funext u
    simp [matrix_sum_iff_lem_12]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [sumDef_10]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(matrix_linear_iff_lem_502 _ _).1 (col q.2) q.1, (matrix_linear_iff_lem_502 _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem matrix_linear_prop_lem_1896 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit (A j)) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 J (sum_eq_of_has_deriv_lem A) := by
  rw [sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf]
  exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun j _ => (hA j).comap _

theorem nat_deg_sum_le_lem_18 (D : Data2 M k) (n : ℕ) : D.matrix_linear_le_lem_1336.natDegree + n < n + 2 * D.PolynomialRingsNs1248 + 1 := by
  have deg : D.matrix_linear_le_lem_1336.natDegree ≤ ∑ v, 2 * D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)
  rw [← Finset.mul_sum, ← Data2.PolynomialRingsNs1248] at deg
  omega

theorem matrix_linear_eq_lem_2508 (D : Data2 M k) {d n m N : ℕ} (hm : m = min d (2 * D.PolynomialRingsNs1248)) (hN : N = n + 2 * D.PolynomialRingsNs1248) :
    D.matrix_linear_le_lem_2438 (d + 1) (n + 1) = (D.matrix_linear_le_lem_1634 (m + 1) (N + 1)).tensorLiouvilleDef_10 (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 (n + 1) (N + 1)) := by
  rw [hm, hN, Data2.matrix_linear_le_lem_2438, Nat.add_min_add_right, add_right_comm n 1]

structure MatrixLinearNs708 (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data2 M k) : Prop where
  prod : CoreArithmeticNs3854 𝒰 𝒰'
  word : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((D.z v).step a)
  prop_fld_1024 : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace MatrixLinearNs708
variable {D D' D'' : Data2 M k} (h : MatrixLinearNs708 𝒰 𝒰' D D' D'')
include h

theorem PolynomialRingsNs1248 : D''.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 + D'.PolynomialRingsNs1248 := by simp only [Data2.PolynomialRingsNs1248, h.R, Finset.sum_add_distrib]

theorem matrix_linear_le_lem_1336 : D''.matrix_linear_le_lem_1336 = D.matrix_linear_le_lem_1336 * D'.matrix_linear_le_lem_1336 := by
  simp only [Data2.matrix_linear_le_lem_1336, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]

theorem polynomialRingsDef_1168 (d d' : ℕ) : ((D.polynomialRingsDef_1168 (d + 1)).convexMeasureDef_624 (D'.polynomialRingsDef_1168 (d' + 1))).map (sumDef_10 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.polynomialRingsDef_1168 (d + d' + 1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (matrix_le_lem_6 _ (core_arithmetic_le_lem_6574 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.core_arithmetic_eq_of_matrix_lem_168 (matrix_linear_prop_lem_1896 fun _ => h.word v _) (matrix_linear_prop_lem_1896 fun _ => h.prop_fld_1024 v _), matrix_eq_lem_46, h.g', h.g'',
    core_arithmetic_eq_of_matrix_lem_102, ← matrix_eq_lem_46]
  refine matrix_le_lem_6 _ (matrix_linear_eq_lem_10012 (U := fun i => (D.z v).step (D.R v - i))
    (U' := fun j => (D'.z v).step (D'.R v - j)) (h_step_hyp_4496 := fun r => (D''.z v).step (D''.R v - r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (FilteredRingGrading.convex_measure_le_lem_2472 ..).trans_eq (congrArg _ (by push_cast; ring))

variable [Infinite K]

theorem matrix_linear_le_lem_1634 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.matrix_linear_le_lem_1634 (d + 1) (n + 1)).convexMeasureDef_624 (D'.matrix_linear_le_lem_1634 (d' + 1) (n' + 1))).map (sumDef_10 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.matrix_linear_le_lem_1634 (d + d' + 1) (n + n' + 1) := by
  have word := (D.matrix_linear_prop_lem_1748 h.word 0 (d + 1)).2
  have prop_fld_1024 := (D'.matrix_linear_prop_lem_1748 h.prop_fld_1024 0 (d' + 1)).2
  refine matrix_iff_lem_18.2 (h.prod.core_arithmetic_le_lem_3238 (fun _ => word.map _) (fun _ => prop_fld_1024.map _) fun i j => ?_)
  rw [← matrix_iff_lem_18, ← h.prod.core_arithmetic_eq_of_matrix_lem_168 word prop_fld_1024, matrix_eq_lem_46,
    core_arithmetic_eq_of_nat_deg_lem (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← matrix_eq_lem_46, ← pow_add]
  exact (matrix_le_lem_6 _ (h.polynomialRingsDef_1168 d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i + j, by omega⟩ le_rfl)

theorem matrix_linear_le_lem_2438 (d d' n n' : ℕ) :
    ((D.matrix_linear_le_lem_2438 (d + 1) (n + 1)).convexMeasureDef_624 (D'.matrix_linear_le_lem_2438 (d' + 1) (n' + 1))).map (sumDef_10 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.matrix_linear_le_lem_2438 (d + d' + 1) (n + n' + 1) := by
  have PolynomialRingsNs1248 := h.PolynomialRingsNs1248
  have le : min d (2 * D.PolynomialRingsNs1248) + min d' (2 * D'.PolynomialRingsNs1248) + 1 ≤ d + d' + 1 := by omega
  refine le_trans ?_ (D''.mono_abs_eq_lem_10 le _)
  rw [matrix_linear_eq_lem_2508 D rfl rfl, matrix_linear_eq_lem_2508 D' rfl rfl,
    matrix_linear_eq_lem_2508 D'' (m := min d (2 * D.PolynomialRingsNs1248) + min d' (2 * D'.PolynomialRingsNs1248)) (N := n + 2 * D.PolynomialRingsNs1248 + (n' + 2 * D'.PolynomialRingsNs1248)) (by omega)
      (by omega), matrix_iff_lem_18, submodule_matrix_abs_lt_lem, h.matrix_linear_le_lem_1336, ← core_arithmetic_eq_of_nat_deg_lem (nat_deg_sum_le_lem_18 D n) (nat_deg_sum_le_lem_18 D' n'), ← submodule_matrix_abs_lt_lem]
  exact (core_arithmetic_le_of_matrix_lem_74 ..).trans (matrix_le_lem_8 _ (matrix_iff_lem_18.1 (h.matrix_linear_le_lem_1634 (by omega) (by omega))))

theorem convex_measure_eq_lem_120 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.matrixLinearDef_1052 (d + 1)).convex_measure_eq_lem_120 p ⊓ (D'.matrixLinearDef_1052 (d' + 1)).convex_measure_eq_lem_120 p ≤ (D''.matrixLinearDef_1052 (d + d' + 1)).convex_measure_eq_lem_120 p := by
  rw [D.matrix_linear_eq_lem_7538 _ hp, D'.matrix_linear_eq_lem_7538 _ hp, D''.matrix_linear_eq_lem_7538 _ hp]
  refine le_trans ?_ (matrix_le_lem_6 _ (h.matrix_linear_le_lem_2438 d d' d d'))
  rw [matrix_eq_lem_46, core_arithmetic_eq_lem_13434, ← matrix_eq_lem_46,
    h.prod.core_arithmetic_eq_of_matrix_lem_168 (D.matrix_linear_prop_lem_1748 h.word _ _).1 (D'.matrix_linear_prop_lem_1748 h.prop_fld_1024 _ _).1]
  exact fun y hy => matrix_linear_iff_lem_948.2 ⟨fun _ => y (), matrix_linear_iff_lem_1110.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩

theorem matrix_linear_eq_lem_192 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a ⊓ (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step b ≤ (D''.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (a + b) := by
  have bot : ∀ E : Data2 M k, (E.matrixLinearDef_1052 0).convex_measure_eq_lem_120 p = ⊥ := fun E => by rw [E.matrix_linear_eq_lem_7538 _ hp, E.matrix_linear_eq_lem_8132, CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  simp only [Data2.convex_measure_eq_lem_4358]
  rcases ha : D.IsArtinGaloisLtPred2 a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb : D'.IsArtinGaloisLtPred2 b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.convex_measure_eq_lem_120 hp d d').trans (MatrixLinearNs1896.mono_le_lem_2 (D''.mono_abs_eq_lem_10 ?_) p)
  have ceil := Int.ceil_add_le a b
  have PolynomialRingsNs1248 := h.PolynomialRingsNs1248
  simp only [Data2.IsArtinGaloisLtPred2] at ha hb ⊢
  omega

theorem add {p : K × K} (hp : p ≠ 0) : D''.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ D'.matrixLinearDef_38.convex_measure_eq_lem_120 p :=
  (FilteredRingGrading.convex_measure_eq_lem_494 (h.matrix_linear_eq_lem_192 hp) (by
    simp only [Data2.sum_eq_lem_2154 _ hp, h.z, FilteredRingGrading.convex_measure_eq_lem_1062, Finset.sum_add_distrib, le_refl])).symm
end MatrixLinearNs708

end CoreArithmeticNs2876
end ConvexMeasureNs2026
end PlacedTensorLiouville
