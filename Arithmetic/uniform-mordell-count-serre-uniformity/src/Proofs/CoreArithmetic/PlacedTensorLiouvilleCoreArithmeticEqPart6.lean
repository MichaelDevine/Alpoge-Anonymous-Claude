module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure462
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDirectedCoreArithmeticEq

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace MatrixLinearNs2790
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} {k k' : ℕ}

theorem core_arithmetic_eq_lem_14536 {D : Data2 M k} {D' : Data2 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (h_step_hyp_14068 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.polynomialRingsDef_1168 n = D.polynomialRingsDef_1168 n := by
  have node : ∀ v, coeffSumDef_2 (D'.g (e v)) (convexMeasureDef_462 D' (e v)) n = coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : convexMeasureDef_462 D' (e v) = convexMeasureDef_462 D v := funext fun j => by
      rw [convexMeasureDef_462, convexMeasureDef_462, hz, FilteredRingGrading.convex_measure_eq_zero_lem_412, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, matrix_linear_eq_of_det_mono_lem_2 (D.det v) (D'.det _) hc (mono_iff_lem_10 D v)]
  have free : ∀ w ∉ Set.range e, coeffSumDef_2 (D'.g w) (convexMeasureDef_462 D' w) n = ⊤ := fun w hw =>
    matrix_eq_zero_of_det_lem_4 (D'.det w) (fun j => by rw [convexMeasureDef_462, h0 w hw, h_step_hyp_14068 w hw]; exact FilteredRingGrading.convex_measure_lt_lem_302 (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem matrix_eq_lem_2642 {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.polynomialRingsDef_1168 n = (D.polynomialRingsDef_1168 n).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [CoreArithmeticDirectedNs.matrix_eq_lem_2570, Data2.polynomialRingsDef_1168, Data2.polynomialRingsDef_1168, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  refine iInf_congr fun v => ?_
  rw [← CoreArithmeticDirectedNs.matrix_eq_lem_2570, Sub.matrix_eq_lem_46, hg, hz, hR, polynomial_rings_eq_of_matrix_lem_104]

theorem core_arithmetic_eq_lem_22780 {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.matrix_linear_le_lem_2438 e e' = φ.app _ (D.matrix_linear_le_lem_2438 e e') := by
  have artinGaloisDef_1432 : ∀ n, D'.polynomialRingsDef_1168 n = φ.app _ (D.polynomialRingsDef_1168 n) := fun n => by
    rw [Data2.polynomialRingsDef_1168, Data2.polynomialRingsDef_1168, hφ.convex_measure_eq_lem_398]
    refine iInf_congr fun v => ?_
    rw [φ.core_arithmetic_eq_lem_4674, hg, hR, sum_eq_of_has_deriv_lem, sum_eq_of_has_deriv_lem, hφ.convex_measure_eq_lem_398]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.matrix_fld_26 _ _).symm)
  have h_step_hyp_6720 : ∀ n n', D'.matrix_linear_le_lem_1634 n n' = φ.app _ (D.matrix_linear_le_lem_1634 n n') := fun n n' => by
    rw [Data2.matrix_linear_le_lem_1634, Data2.matrix_linear_le_lem_1634, hφ.matrix_linear_eq_lem_13568]
    exact iSup_congr fun i => by rw [φ.core_arithmetic_eq_lem_4674, artinGaloisDef_1432]
  have range : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 := by rw [Data2.PolynomialRingsNs1248, hR, Data2.PolynomialRingsNs1248]
  have matrix_linear_le_lem_1336 : D'.matrix_linear_le_lem_1336 = D.matrix_linear_le_lem_1336 := by rw [Data2.matrix_linear_le_lem_1336, hg, hR, Data2.matrix_linear_le_lem_1336]
  rw [Data2.matrix_linear_le_lem_2438, Data2.matrix_linear_le_lem_2438, φ.matrix_fld_26, ← h_step_hyp_6720, range, matrix_linear_le_lem_1336]

theorem core_arithmetic_le_lem_4120 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (n : ℕ) : (D.polynomialRingsDef_1168 n).matrixLinearDef_58 f ≤ D'.polynomialRingsDef_1168 n := by
  refine core_arithmetic_iff_lem_532.2 fun x hx => matrix_linear_iff_lem_268.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_268.1 hx v
  refine ⟨fun j => f.1 (y j), (matrix_linear_iff_lem_502 _ _).2 fun j => ?_, by rw [hg, matrix_linear_eq_of_matrix_lem_794]⟩
  rw [convexMeasureDef_462, hR]
  exact hz v _ ⟨_, (matrix_linear_iff_lem_502 _ _).1 hy j, rfl⟩

def IsCoreArithmeticLePred412 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M :=
  ⟨fun e => (𝔟.b e).IsMatrixLinearIffPred130 f, fun α β e h => Sub.ext fun x => by
    rw [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_148, matrix_linear_iff_lem_148, ← 𝔟.sat α β e h, matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_794]⟩

theorem core_arithmetic_le_lem_6220 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : ∀ e, (𝔟.b e).matrixLinearDef_58 f ≤ h_step_hyp_22880.b e) (p : K × K) :
    (𝔟.convex_measure_eq_lem_120 p).matrixLinearDef_58 f ≤ h_step_hyp_22880.convex_measure_eq_lem_120 p := by
  rw [MatrixLinearNs1896.convex_measure_eq_lem_120, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  exact iSup_mono fun e => (matrix_linear_eq_of_matrix_lem_478 f _ _).trans_le (Sub.matrix_le_lem_6 _ (h e))

theorem core_arithmetic_iff_lem_1038 (γ : GL (Fin 2) K) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} : 𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ ≤ h_step_hyp_22880 ↔ 𝔟 ≤ h_step_hyp_22880.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ⁻¹ :=
  forall_congr' fun e => matrix_iff_lem_18.trans (by
    change _ ↔ _ ≤ (h_step_hyp_22880.b e).map _
    rw [CoreArithmeticDirectedNs.matrix_eq_lem_2570, inv_inv])

variable [Infinite K]

theorem core_arithmetic_eq_lem_9908 {D : Data2 M k} {D' : Data2 M k'} {q : ℤ} (hG : ∀ n, D'.polynomialRingsDef_1168 n = D.polynomialRingsDef_1168 n)
    (hR : (D'.PolynomialRingsNs1248 : ℤ) = D.PolynomialRingsNs1248 + q) (a : ℝ) : D'.matrixLinearDef_38.step (a + q) = D.matrixLinearDef_38.step a := by
  have idx : D'.IsArtinGaloisLtPred2 (a + q) = D.IsArtinGaloisLtPred2 a := by
    rw [Data2.IsArtinGaloisLtPred2, Data2.IsArtinGaloisLtPred2, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.matrixLinearDef_1052 (D'.IsArtinGaloisLtPred2 (a + q)) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)
  rw [idx, matrix_linear_ne_lem_22 (hG _)]

theorem core_arithmetic_eq_lem_10346 {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.matrixLinearDef_1052 e = (D.matrixLinearDef_1052 e).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [core_arithmetic_iff_lem_1038, matrix_linear_iff_lem_988, matrix_linear_iff_lem_988, matrix_eq_lem_2642 γ hg hz hR, matrix_iff_lem_18]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [CoreArithmeticDirectedNs.matrix_eq_lem_2570, inv_inv]

theorem core_arithmetic_le_lem_5856 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.matrix_linear_le_lem_2438 e e').matrixLinearDef_58 f ≤ D'.matrix_linear_le_lem_2438 e e' :=
  (submodule_eq_lem_330 f).l_le (D.matrix_linear_le_lem_382 (𝔟 := IsCoreArithmeticLePred412 f (D'.matrixLinearDef_1052 e))
    ((submodule_eq_lem_330 f).le_u ((core_arithmetic_le_lem_4120 hg hR hz e).trans (D'.matrix_linear_ne_zero_lem_210 le_rfl))) e')

theorem core_arithmetic_le_lem_4010 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.matrixLinearDef_38.step a).b e).matrixLinearDef_58 f ≤ (D'.matrixLinearDef_38.step a).b e := by
  obtain ⟨R, h, h'⟩ := matrix_linear_prop_lem_1324 D D'
  rw [← matrix_linear_eq_lem_11228 D R h, ← matrix_linear_eq_lem_11228 D' R h']
  exact core_arithmetic_le_lem_5856 (D := matrixLinearDef_1106 D R h) (D' := matrixLinearDef_1106 D' R h') hg rfl hz _ e

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
