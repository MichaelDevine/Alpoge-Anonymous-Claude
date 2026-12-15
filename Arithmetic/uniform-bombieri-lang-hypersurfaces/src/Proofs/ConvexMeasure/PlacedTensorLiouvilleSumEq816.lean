module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart6
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCellsCoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem sum_eq_lem_816 {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.matrixLinearDef_38.step (a + (∑ v, q v : ℤ)) = D.matrixLinearDef_38.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have h_step_hyp_14068 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, ConvexMeasureNs836 (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have convex_measure_eq_lem_2568 : ∀ w, ConvexMeasureNs836 (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).convex_measure_eq_lem_126 (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, h_step_hyp_14068 w hw]
      exact ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' h_step_hyp_14068 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D R int, ← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' R' convex_measure_eq_lem_2568]
  exact MatrixLinearNs2790.core_arithmetic_eq_lem_9908 (MatrixLinearNs2790.core_arithmetic_eq_lem_14536 (D := MatrixLinearNs2790.matrixLinearDef_1106 D R int) (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' R' convex_measure_eq_lem_2568) hg hz h0 hR h_step_hyp_14068) sum a
theorem sum_eq_lem_1406 {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).convex_measure_eq_lem_126 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (c • p) = (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 (∑ v, q v : ℤ) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  change (D'.matrixLinearDef_38.step a).convex_measure_eq_lem_120 (c • p) = (D.matrixLinearDef_38.step (a - (∑ v, q v : ℤ))).convex_measure_eq_lem_120 p
  rw [MatrixLinearNs1896.convex_measure_le_lem_1786 _ p hc, ← ConvexMeasureNs2026.sum_eq_lem_816 D D' e q hg hz h0, sub_add_cancel]
theorem convex_measure_le_lem_2064 (D D' : Data2 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.matrixLinearDef_38.step a ≤ D'.matrixLinearDef_38.step a := fun e => by
  simpa only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784] using
    MatrixLinearNs2790.core_arithmetic_le_lem_4010 (f := 1) hg.symm (fun v b => (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784 _).trans_le (hz v b)) a e
theorem convex_measure_eq_lem_6746 (D D' : Data2 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.matrixLinearDef_38.step a = (D.matrixLinearDef_38.step a).artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ := by
  have int : ∀ v, ConvexMeasureNs836 (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' D.R int]
  exact MatrixLinearNs2790.core_arithmetic_eq_lem_10346 (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' D.R int) γ hg hz rfl _
theorem convex_measure_eq_of_matrix_det_lem_16 (D D' : Data2 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  FilteredRingGrading.ext (funext fun a => (congrArg (MatrixLinearNs1896.convex_measure_eq_lem_120 · p)
    (convex_measure_eq_lem_6746 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (MatrixLinearNs1896.convex_measure_eq_lem_1338 _ _ p))
theorem convex_measure_prop_lem_854 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.z v)) (a : ℝ) :
    D'.matrixLinearDef_38.step a = (D.matrixLinearDef_38.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := MatrixLinearNs2790.matrix_linear_prop_lem_1324 D D'
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D R h, ← MatrixLinearNs2790.matrix_linear_eq_lem_11228 D' R h']
  exact MatrixLinearNs1896.ext (funext (MatrixLinearNs2790.core_arithmetic_eq_lem_22780 (fun ι _ => convex_measure_eq_lem_4046 φ hφ ι) (D := MatrixLinearNs2790.matrixLinearDef_1106 D R h) (D' := MatrixLinearNs2790.matrixLinearDef_1106 D' R h') hg
    (fun v b => congrArg (FilteredRingGrading.step · b) (hz v)) rfl _))
theorem convex_measure_prop_lem_110 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.z v)) (p : K × K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) :=
  FilteredRingGrading.ext (funext fun a => (congrArg (MatrixLinearNs1896.convex_measure_eq_lem_120 · p) (convex_measure_prop_lem_854 φ hφ D D' hg hz a)).trans (MatrixLinearNs1896.matrix_eq_lem_2718 _ φ hφ p))
theorem convex_measure_le_lem_3352 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.convexMeasureDef_370 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p') := by
  obtain ⟨R, h, h'⟩ := MatrixLinearNs2790.matrix_linear_prop_lem_1324 D D'
  rw [← MatrixLinearNs2790.matrix_linear_eq_lem_8952 D R h, ← MatrixLinearNs2790.matrix_linear_eq_lem_8952 D' R h']
  set D₁ := MatrixLinearNs2790.matrixLinearDef_1106 D R h
  set D₁' := MatrixLinearNs2790.matrixLinearDef_1106 D' R h'
  have range : D₁'.PolynomialRingsNs1248 = D₁.PolynomialRingsNs1248 := rfl
  have artin_galois_eq_lem_4804 : ∑ v, (D₁'.z v).integrable_integral_eq_of_tendsto_lem = ∑ v, (D₁.z v).integrable_integral_eq_of_tendsto_lem :=
    Finset.sum_congr rfl fun v _ => (congrArg FilteredRingGrading.integrable_integral_eq_of_tendsto_lem (hz v)).trans (d.convex_measure_eq_lem_242 _)
  have core_arithmetic_le_lem_5164 := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.PolynomialRingsNs1248)) =>
    (d.matrix_linear_eq_lem_8036 _ _).ge.trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (convex_measure_le_lem_4294 d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.sum_mem_lem_1246 hp, ← range, D₁'.sum_mem_lem_1246 hp', artin_galois_eq_lem_4804, d.mass_2] at core_arithmetic_le_lem_5164
  exact (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by linarith)
theorem convex_measure_ne_zero_lem_98 (D : Data2 M k) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (hf : ∀ v a, ((D.z v).step a).matrixLinearDef_58 f ≤ (D.z v).step a) :
    (∀ e, (D.polynomialRingsDef_1168 e).matrixLinearDef_58 f ≤ D.polynomialRingsDef_1168 e) ∧ (∀ e e', (D.matrix_linear_le_lem_2438 e e').matrixLinearDef_58 f ≤ D.matrix_linear_le_lem_2438 e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a).matrixLinearDef_58 f ≤ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a :=
  ⟨MatrixLinearNs2790.core_arithmetic_le_lem_4120 rfl rfl hf, MatrixLinearNs2790.core_arithmetic_le_lem_5856 rfl rfl hf, fun p _ a => MatrixLinearNs2790.core_arithmetic_le_lem_6220 (MatrixLinearNs2790.core_arithmetic_le_lem_4010 rfl hf a) p⟩
theorem convex_measure_prop_lem_228 (n n' : M.F) (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (D : Data2 M k) (hk : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : FilteredRingGrading.WittSubspacePointsNs4 n n' (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := fun a => by
  have word : CoreArithmeticNs170.ConvexMeasureNs104 {U | FilteredRingGrading.ConvexMeasureShiftNs2 n n' U} Unit ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a) := by
    rw [D.convex_measure_eq_lem_4358, D.matrix_linear_eq_lem_7538 _ hp]
    exact (D.matrix_linear_prop_lem_1748 (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [ConvexMeasureNs826.convex_measure_iff_lem_214] using ConvexMeasureNs826.convex_measure_prop_lem_70 hn (fun _ hU => hU) word
theorem sum_eq_lem_310 (c : ConvexMeasureNs20 M) (D D' : Data2 M k) (hg : D'.g = D.g)
    (hk : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, matrix_linear_eq_zero_lem_1342, total, IsAbsExistsPred156, steps, -, polynomial_rings_prop_lem_2038⟩ := c.convex_measure_eq_lem_58
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (MatrixLinearNs2790.core_arithmetic_le_of_sum_lem_32 matrix_linear_eq_zero_lem_1342 total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let AbelianHeightsNs490 : Data2 M k :=
      { D with z := fun v => (D.z v).convex_measure_eq_lem_126 (a v * m : ℤ), R := _, int := fun v => (D.int v).convex_measure_eq_lem_126 _ }
    have shift := sum_eq_lem_816 D AbelianHeightsNs490 (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.matrixLinearDef_38.step b).convex_measure_eq_lem_120 p).matrixLinearDef_58 (π m) ≤ _
    rw [← shift]
    refine MatrixLinearNs2790.core_arithmetic_le_lem_6220 (MatrixLinearNs2790.core_arithmetic_le_lem_4010 (D := AbelianHeightsNs490) hg (fun v b' => ?_) _) p
    rw [hz]
    exact MatrixLinearNs2790.core_arithmetic_le_lem_5762 IsAbsExistsPred156 (fun b'' => (polynomial_rings_prop_lem_2038 _).1 (hk v b'')) (a v) m b'
  · simp only [D.sum_eq_lem_2154 hp, D'.sum_eq_lem_2154 hp, hz, FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end ConvexMeasureNs2026
end PlacedTensorLiouville
