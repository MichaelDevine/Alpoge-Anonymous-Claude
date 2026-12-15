module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure462Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff
import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq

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

private theorem core_arithmetic_le_lem_6732 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {J : Type} [Fintype J] {A B : J → M.Sub Unit}
    (h : ∀ j, (A j).matrixLinearDef_58 f ≤ B j) : (sum_eq_of_has_deriv_lem A).matrixLinearDef_58 f ≤ sum_eq_of_has_deriv_lem B :=
  core_arithmetic_iff_lem_532.2 fun x hx =>
    (matrix_linear_iff_lem_502 _ _).2 fun j => core_arithmetic_iff_lem_532.1 (h j) (fun _ => x j) ((matrix_linear_iff_lem_502 _ _).1 hx j)

private theorem matrix_linear_eq_lem_12868 {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (sum_eq_of_has_deriv_lem A) = sum_eq_of_has_deriv_lem fun j => φ.app Unit (A j) := by
  unfold sum_eq_of_has_deriv_lem; rw [hφ.convex_measure_eq_lem_398]; exact iInf_congr fun j => φ.matrix_fld_26 _ _

theorem core_arithmetic_eq_lem_14536 {D : Data2 M k} {D' : Data2 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (h_step_hyp_14068 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.polynomialRingsDef_1168 n = D.polynomialRingsDef_1168 n := by
  have core_arithmetic_eq_lem_15176 : ∀ v, coeffSumDef_2 (D'.g (e v)) (convexMeasureDef_462 D' (e v)) n = coeffSumDef_2 (D.g v) (convexMeasureDef_462 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have hl : convexMeasureDef_462 D' (e v) = convexMeasureDef_462 D v := funext fun j => by
      have : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
      simp only [convexMeasureDef_462, hz, FilteredRingGrading.convex_measure_eq_zero_lem_412, this]; congr 1; ring
    rw [matrix_linear_eq_of_det_mono_lem_2 (D.det v) (D'.det _) hc (mono_iff_lem_10 D' _), hl]
  ext x
  simp only [matrix_linear_iff_lem_268]
  refine ⟨fun h v => core_arithmetic_eq_lem_15176 v ▸ h (e v), fun h w => ?_⟩
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact (core_arithmetic_eq_lem_15176 v).symm ▸ h v
  · rw [matrix_eq_zero_of_det_lem_4 (D'.det w) fun j => by simp [convexMeasureDef_462, h0 w hw, h_step_hyp_14068 w hw, FilteredRingGrading.convex_measure_ne_zero_lem_168]]
    trivial

theorem matrix_eq_lem_2642 {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.polynomialRingsDef_1168 n = (D.polynomialRingsDef_1168 n).map (matrixDef_736 (γ : Matrix (Fin 2) (Fin 2) K) n) := by
  simp only [Data2.polynomialRingsDef_1168, hg, hz, hR, polynomial_rings_eq_of_matrix_lem_104, ← Sub.matrix_eq_lem_46, CoreArithmeticDirectedNs.matrix_eq_lem_2570 γ,
      ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]

theorem core_arithmetic_eq_lem_22780 {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.matrix_linear_le_lem_2438 e e' = φ.app _ (D.matrix_linear_le_lem_2438 e e') := by
  have hG : ∀ n, D'.polynomialRingsDef_1168 n = φ.app _ (D.polynomialRingsDef_1168 n) := fun n => by
    simp only [Data2.polynomialRingsDef_1168, hφ.convex_measure_eq_lem_398, φ.core_arithmetic_eq_lem_4674, matrix_linear_eq_lem_12868 hφ, hz, hg, hR]
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 := by simp only [Data2.PolynomialRingsNs1248, hR]
  have hl : D'.matrix_linear_le_lem_1336 = D.matrix_linear_le_lem_1336 := by simp only [Data2.matrix_linear_le_lem_1336, hg, hR]
  simp only [Data2.matrix_linear_le_lem_2438]
  rw [h_eq_hyp_1778, hl]
  simp only [Data2.matrix_linear_le_lem_1634, hG, φ.matrix_fld_26, hφ.matrix_linear_eq_lem_13568, φ.core_arithmetic_eq_lem_4674]

theorem core_arithmetic_le_lem_4120 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (n : ℕ) : (D.polynomialRingsDef_1168 n).matrixLinearDef_58 f ≤ D'.polynomialRingsDef_1168 n := by
  simp only [Data2.polynomialRingsDef_1168, hg, hR]
  exact le_iInf fun v => (Sub.core_arithmetic_le_lem_2282 f (iInf_le _ v)).trans <| by
    rw [matrix_linear_eq_of_matrix_lem_478]; exact matrix_le_lem_6 _ (core_arithmetic_le_lem_6732 fun j => hz v _)

def IsCoreArithmeticLePred412 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M :=
  ⟨fun e => (𝔟.b e).IsMatrixLinearIffPred130 f, fun α β e h => Sub.ext fun x => by
    show (fun i => f.1 (arithmeticAction _ (matrixDef_328 α β e) x i)) ∈ (𝔟.b (e + 1)).1 ↔ (fun i => f.1 (x i)) ∈ (𝔟.b e).1
    rw [← matrix_linear_eq_of_matrix_lem_794, ← 𝔟.sat α β e h]; rfl⟩

theorem core_arithmetic_le_lem_6220 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : ∀ e, (𝔟.b e).matrixLinearDef_58 f ≤ h_step_hyp_22880.b e) (p : K × K) :
    (𝔟.convex_measure_eq_lem_120 p).matrixLinearDef_58 f ≤ h_step_hyp_22880.convex_measure_eq_lem_120 p := by
  simp only [MatrixLinearNs1896.convex_measure_eq_lem_120, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  exact iSup_mono fun e => (matrix_linear_eq_of_matrix_lem_478 f _ _).trans_le (matrix_le_lem_6 _ (h e))

theorem core_arithmetic_iff_lem_1038 (γ : GL (Fin 2) K) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} : 𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ ≤ h_step_hyp_22880 ↔ 𝔟 ≤ h_step_hyp_22880.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ⁻¹ := by
  rw [MatrixLinearNs1896.convex_measure_iff_lem, MatrixLinearNs1896.convex_measure_iff_lem]
  refine forall_congr' fun e => ?_
  change (𝔟.b e).map _ ≤ _ ↔ _ ≤ (h_step_hyp_22880.b e).map _
  rw [matrix_iff_lem_18, CoreArithmeticDirectedNs.matrix_eq_lem_2570 γ⁻¹, inv_inv]

variable [Infinite K]

theorem core_arithmetic_eq_lem_9908 {D : Data2 M k} {D' : Data2 M k'} {q : ℤ} (hG : ∀ n, D'.polynomialRingsDef_1168 n = D.polynomialRingsDef_1168 n)
    (hR : (D'.PolynomialRingsNs1248 : ℤ) = D.PolynomialRingsNs1248 + q) (a : ℝ) : D'.matrixLinearDef_38.step (a + q) = D.matrixLinearDef_38.step a := by
  show D'.matrixLinearDef_1052 (D'.IsArtinGaloisLtPred2 (a + q)) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)
  have : D'.IsArtinGaloisLtPred2 (a + q) = D.IsArtinGaloisLtPred2 a := by
    simp only [Data2.IsArtinGaloisLtPred2, Int.ceil_add_intCast, hR]; congr 1; ring
  rw [this]; exact matrix_linear_ne_lem_22 (hG _)

theorem core_arithmetic_eq_lem_10346 {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.matrixLinearDef_1052 e = (D.matrixLinearDef_1052 e).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ := by
  refine le_antisymm (matrix_linear_iff_lem_988.2 ?_) ((core_arithmetic_iff_lem_1038 γ).2 (matrix_linear_iff_lem_988.2 ?_))
  · rw [matrix_eq_lem_2642 γ hg hz hR]; exact matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_210 le_rfl)
  · rw [matrix_eq_lem_2642 (D := D') (D' := D) γ⁻¹ (fun v => by rw [hg, mul_assoc, Units.mul_inv,
      mul_one]) hz.symm hR.symm]
    exact matrix_le_lem_6 _ (D'.matrix_linear_ne_zero_lem_210 le_rfl)

theorem core_arithmetic_le_lem_5856 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.matrix_linear_le_lem_2438 e e').matrixLinearDef_58 f ≤ D'.matrix_linear_le_lem_2438 e e' := by
  have h : D.matrixLinearDef_1052 e ≤ IsCoreArithmeticLePred412 f (D'.matrixLinearDef_1052 e) :=
    matrix_linear_iff_lem_988.2 ((submodule_eq_lem_330 f _ _).1 ((core_arithmetic_le_lem_4120 hg hR hz e).trans (D'.matrix_linear_ne_zero_lem_210 le_rfl)))
  exact (submodule_eq_lem_330 f _ _).2 (MatrixLinearNs1896.convex_measure_iff_lem.1 h e')

theorem core_arithmetic_le_lem_4010 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {D D' : Data2 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.matrixLinearDef_38.step a).b e).matrixLinearDef_58 f ≤ (D'.matrixLinearDef_38.step a).b e := by
  obtain ⟨R, h, h'⟩ := matrix_linear_prop_lem_1324 D D'
  rw [← matrix_linear_eq_lem_11228 D R h, ← matrix_linear_eq_lem_11228 D' R h']
  exact core_arithmetic_le_lem_5856 (D := matrixLinearDef_1106 D R h) (D' := matrixLinearDef_1106 D' R h') hg rfl hz _ e

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
