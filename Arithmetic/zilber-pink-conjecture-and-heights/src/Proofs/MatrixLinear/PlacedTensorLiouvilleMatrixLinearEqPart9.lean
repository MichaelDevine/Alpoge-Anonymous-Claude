module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum10Part2
import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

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
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (h_step_hyp_4496 (q.1 + q.2)).1 := fun q =>
    CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(matrix_linear_iff_lem_502 _ _).1 ((matrix_linear_iff_lem_1110.1 hx).1 q.2) q.1, (matrix_linear_iff_lem_502 _ _).1 ((matrix_linear_iff_lem_1110.1 hx).2 q.1) q.2⟩)
  refine (matrix_linear_iff_lem_502 _ _).2 fun r => ?_
  rw [show (fun _ : Unit => arithmeticAction M.W (sumDef_10 K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [matrix_sum_iff_lem_12, sumDef_10, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem matrix_linear_prop_lem_1896 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit (A j)) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 J (sum_eq_of_has_deriv_lem A) := by
  rw [sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf]
  exact CoreArithmeticNs170.ConvexMeasureNs104.witt_subspace_eq_of_ideal_lem _ fun j _ => CoreArithmeticNs170.ConvexMeasureNs104.comap _ (hA j)

theorem nat_deg_sum_le_lem_18 (D : Data2 M k) (n : ℕ) : D.matrix_linear_le_lem_1336.natDegree + n < n + 2 * D.PolynomialRingsNs1248 + 1 := by
  have : D.matrix_linear_le_lem_1336.natDegree ≤ 2 * D.PolynomialRingsNs1248 := by
    rw [Data2.matrix_linear_le_lem_1336, Data2.PolynomialRingsNs1248, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)
  omega

theorem matrix_linear_eq_lem_2508 (D : Data2 M k) {d n m N : ℕ} (hm : m = min d (2 * D.PolynomialRingsNs1248)) (hN : N = n + 2 * D.PolynomialRingsNs1248) :
    D.matrix_linear_le_lem_2438 (d + 1) (n + 1) = (D.matrix_linear_le_lem_1634 (m + 1) (N + 1)).tensorLiouvilleDef_10 (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 (n + 1) (N + 1)) := by
  subst hm hN
  simp only [Data2.matrix_linear_le_lem_2438]
  rw [show min (d + 1) (2 * D.PolynomialRingsNs1248 + 1) = min d (2 * D.PolynomialRingsNs1248) + 1 by omega,
    show n + 1 + 2 * D.PolynomialRingsNs1248 = n + 2 * D.PolynomialRingsNs1248 + 1 by omega]

private theorem matrix_linear_exists_lem_886 (D : Data2 M k) (v : Fin k) (e : ℕ) :
    D.polynomialRingsDef_1168 e ≤ (sum_eq_of_has_deriv_lem fun j : Fin e => (D.z v).step (D.R v - j)).map (matrixDef_736 (D.g v) e) :=
  iInf_le (fun w => (sum_eq_of_has_deriv_lem fun j : Fin e => (D.z w).step (D.R w - j)).map (matrixDef_736 (D.g w) e)) v

private theorem matrix_linear_le_lem_2368 (D : Data2 M k) {a : ℝ} {d : ℕ} (h : D.IsArtinGaloisLtPred2 a = d + 1) : a ≤ D.PolynomialRingsNs1248 - d := by
  have : ⌈a⌉ ≤ (D.PolynomialRingsNs1248 : ℤ) - d := by simp only [Data2.IsArtinGaloisLtPred2] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem submodule_le_lem_260 (S T : M.Sub Unit) : S ⊓ T ≤ (S.convexMeasureDef_624 T).map (IsCoreArithmeticExistsPred526 K fun _ : Unit => ((), ())) :=
  CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun u hu => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.2
    ⟨fun _ => u (), matrix_linear_iff_lem_1110.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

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
  simp only [Data2.matrix_linear_le_lem_1336, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem polynomialRingsDef_1168 (d d' : ℕ) : ((D.polynomialRingsDef_1168 (d + 1)).convexMeasureDef_624 (D'.polynomialRingsDef_1168 (d' + 1))).map (sumDef_10 K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.polynomialRingsDef_1168 (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (matrix_le_lem_6 _ (core_arithmetic_le_lem_6574 (matrix_linear_exists_lem_886 D v _) (h.g' ▸ matrix_linear_exists_lem_886 D' v _))).trans ?_
  rw [← h.prod.core_arithmetic_eq_of_matrix_lem_168 (matrix_linear_prop_lem_1896 fun j => h.word v _) (matrix_linear_prop_lem_1896 fun j => h.prop_fld_1024 v _), matrix_eq_lem_46,
    core_arithmetic_eq_of_matrix_lem_102, ← matrix_eq_lem_46, h.g'']
  exact matrix_le_lem_6 _ (matrix_linear_eq_lem_10012 (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (h_step_hyp_4496 := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem matrix_linear_le_lem_1634 {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.matrix_linear_le_lem_1634 (d + 1) (n + 1)).convexMeasureDef_624 (D'.matrix_linear_le_lem_1634 (d' + 1) (n' + 1))).map (sumDef_10 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.matrix_linear_le_lem_1634 (d + d' + 1) (n + n' + 1) := by
  have hW := (D.matrix_linear_prop_lem_1748 h.word 0 (d + 1)).2
  have hW' := (D'.matrix_linear_prop_lem_1748 h.prop_fld_1024 0 (d' + 1)).2
  simp only [Data2.matrix_linear_le_lem_1634]
  rw [matrix_iff_lem_18]
  refine h.prod.core_arithmetic_le_lem_3238 (fun i => CoreArithmeticNs170.ConvexMeasureNs104.map _ hW) (fun i => CoreArithmeticNs170.ConvexMeasureNs104.map _ hW') fun i i' => ?_
  rw [← matrix_iff_lem_18, ← h.prod.core_arithmetic_eq_of_matrix_lem_168 hW hW', matrix_eq_lem_46,
    core_arithmetic_eq_of_nat_deg_lem (by simp; omega) (by simp; omega), ← matrix_eq_lem_46, ← pow_add]
  exact (matrix_le_lem_6 _ (h.polynomialRingsDef_1168 d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem matrix_linear_le_lem_2438 (d d' n n' : ℕ) :
    ((D.matrix_linear_le_lem_2438 (d + 1) (n + 1)).convexMeasureDef_624 (D'.matrix_linear_le_lem_2438 (d' + 1) (n' + 1))).map (sumDef_10 K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.matrix_linear_le_lem_2438 (d + d' + 1) (n + n' + 1) := by
  have hR := h.PolynomialRingsNs1248
  refine le_trans ?_ (D''.mono_abs_eq_lem_10
    (show min d (2 * D.PolynomialRingsNs1248) + min d' (2 * D'.PolynomialRingsNs1248) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [matrix_linear_eq_lem_2508 D rfl rfl, matrix_linear_eq_lem_2508 D' rfl rfl, matrix_linear_eq_lem_2508 D'' (d := min d (2 * D.PolynomialRingsNs1248) + min d' (2 * D'.PolynomialRingsNs1248))
    (n := n + n') (m := min d (2 * D.PolynomialRingsNs1248) + min d' (2 * D'.PolynomialRingsNs1248)) (N := n + 2 * D.PolynomialRingsNs1248 + (n' + 2 * D'.PolynomialRingsNs1248))
    (by omega) (by omega)]
  rw [← matrix_iff_lem_18, matrix_eq_lem_46, h.matrix_linear_le_lem_1336, ← core_arithmetic_eq_of_nat_deg_lem (nat_deg_sum_le_lem_18 D n) (nat_deg_sum_le_lem_18 D' n'), ← matrix_eq_lem_46]
  exact (matrix_le_lem_6 _ ((matrix_linear_le_of_matrix_lem _ _ _ _).trans (core_arithmetic_le_lem_6574 (matrix_iff_lem_18.2 le_rfl) (matrix_iff_lem_18.2 le_rfl)))).trans
    (h.matrix_linear_le_lem_1634 (by omega) (by omega))

theorem convex_measure_eq_lem_120 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.matrixLinearDef_1052 (d + 1)).convex_measure_eq_lem_120 p ⊓ (D'.matrixLinearDef_1052 (d' + 1)).convex_measure_eq_lem_120 p ≤ (D''.matrixLinearDef_1052 (d + d' + 1)).convex_measure_eq_lem_120 p := by
  rw [D.matrix_linear_eq_lem_7538 _ hp, D'.matrix_linear_eq_lem_7538 _ hp, D''.matrix_linear_eq_lem_7538 _ hp]
  refine (submodule_le_lem_260 _ _).trans ?_
  rw [← h.prod.core_arithmetic_eq_of_matrix_lem_168 (D.matrix_linear_prop_lem_1748 h.word _ _).1 (D'.matrix_linear_prop_lem_1748 h.prop_fld_1024 _ _).1, matrix_eq_lem_46, ← core_arithmetic_eq_lem_13434,
    ← matrix_eq_lem_46]
  exact matrix_le_lem_6 _ (h.matrix_linear_le_lem_2438 d d' d d')

theorem matrix_linear_eq_lem_192 {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a ⊓ (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p).step b ≤ (D''.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (a + b) := by
  rw [D.convex_measure_eq_lem_4358, D'.convex_measure_eq_lem_4358]
  rcases h1 : D.IsArtinGaloisLtPred2 a with _ | d
  · simp [D.matrix_linear_eq_lem_7538 0 hp, D.matrix_linear_eq_lem_8132]
  rcases h2 : D'.IsArtinGaloisLtPred2 b with _ | d'
  · simp [D'.matrix_linear_eq_lem_7538 0 hp, D'.matrix_linear_eq_lem_8132]
  have hc : D''.IsArtinGaloisLtPred2 ((D''.PolynomialRingsNs1248 : ℝ) - d - d') = d + d' + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show ((D''.PolynomialRingsNs1248 : ℝ) - d - d') = (((D''.PolynomialRingsNs1248 : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.convex_measure_eq_lem_120 hp d d').trans ?_
  rw [← hc, ← D''.convex_measure_eq_lem_4358]
  exact (D''.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti (by rw [h.PolynomialRingsNs1248]; push_cast; linarith [matrix_linear_le_lem_2368 D h1, matrix_linear_le_lem_2368 D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ D'.matrixLinearDef_38.convex_measure_eq_lem_120 p := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (h.matrix_linear_eq_lem_192 hp) (le_of_eq ?_)).symm
  rw [D''.sum_eq_lem_2154 hp, D.sum_eq_lem_2154 hp, D'.sum_eq_lem_2154 hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, FilteredRingGrading.convex_measure_eq_lem_1062]
end MatrixLinearNs708

end CoreArithmeticNs2876
end ConvexMeasureNs2026
end PlacedTensorLiouville
