module

public import Proofs.ConvexMeasure.ConvexMeasureNs1874ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370Approx
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {X : ConvexMeasureNs34 a} {ε : ℝ} (Φ : TensorLiouvilleUltraNs X ε)
variable {a' : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (c : ConvexMeasureNs552 (a.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) a') (b' : N.F)

def CoreArithmeticNs226 (v : ArtinGaloisStruct14 p) : N.F := c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v) ⊞₂ b'
variable {c b'}
theorem convex_measure_eq_lem_4346 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') (g : MatrixLinearNs2728 p) {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    a'.convexMeasureDef_370 g (CoreArithmeticNs226 Φ c b' v) = CoreArithmeticNs226 Φ c b' (g.1 v) := by
  rw [CoreArithmeticNs226, convex_measure_eq_lem_1886, hb', CoreArithmeticNs226, ← Φ.prop_fld_2368 g v core_arithmetic_eq_lem_15176]
  exact congrArg (· ⊞₂ b') (c.convex_measure_eq_lem_6662 g _).symm
theorem convex_measure_eq_of_zmod_lem_42 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) (CoreArithmeticNs226 Φ c b' (absZmodDef_34 t)) = tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := convex_measure_eq_of_zmod_lem_512 h
  rw [← convex_measure_eq_lem_7042 a' g (CoreArithmeticNs226 Φ c b' (e p 0)), convex_measure_eq_lem_4346 Φ hb' g (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_4346 Φ hb' g (matrix_linear_ne_zero_lem 1), hg₀, hg₁]

variable (hc : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 Φ.b b')
include hc
theorem convex_measure_eq_lem_7700 (v : ArtinGaloisStruct14 p) : CoreArithmeticNs226 Φ c b' v ⊞₂ c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b = c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v) :=
  hc.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 (hc.polynomial_rings_prop_lem_2038 _).symm
theorem convex_measure_eq_lem_3040 (v : ArtinGaloisStruct14 p) : FilteredRingGrading.WittSubspacePointsNs4 (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b) b' (CoreArithmeticNs226 Φ c b' v) :=
  hc.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (hc.polynomial_rings_prop_lem_2038 _) hc.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652
theorem convex_measure_eq_lem_5322 (z : M.F) (v : ArtinGaloisStruct14 p) :
    tensorLiouvilleDef_126 (c.toConvexMeasureNs2184.convexMeasureDef_370 z) (CoreArithmeticNs226 Φ c b' v) = tensorLiouvilleDef_126 (c.toConvexMeasureNs2184.convexMeasureDef_370 z) (c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H v)) - tensorLiouvilleDef_126 z Φ.b := by
  have h₁ := hc.matrix_linear_eq_lem_3368.symm.convex_measure_le_lem_3684 (hc.polynomial_rings_prop_lem_2038 (Φ.H v)).symm (hc.polynomial_rings_prop_lem_2038 z).symm
  rw [hc.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_22350 (hc.polynomial_rings_prop_lem_2038 z), hc.integral_eq_lem_164] at h₁
  exact h₁
theorem convex_measure_ne_zero_lem_58 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' v) (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b) = 0 := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5322 Φ hc, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_266]
  exact sub_eq_zero.2 ((hc.integral_eq_lem_164 _).trans (convex_measure_eq_zero_lem_1040 Φ core_arithmetic_eq_lem_15176))
theorem convex_measure_eq_lem_3880 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : norm_integral_eq_of_measurable_lem (CoreArithmeticNs226 Φ c b' v) ^ 2 = norm_integral_eq_of_measurable_lem Φ.H₀ ^ 2 - norm_integral_eq_of_measurable_lem Φ.b ^ 2 := by
  have h₁ := convex_measure_le_lem_3988 (CoreArithmeticNs226 Φ c b' v) (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b)
  rw [convex_measure_eq_lem_7700 Φ hc, convex_measure_ne_zero_lem_58 Φ hc core_arithmetic_eq_lem_15176, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, convex_measure_eq_lem_7316 Φ core_arithmetic_eq_lem_15176] at h₁
  linarith
theorem convex_measure_eq_zero_lem_880 : (CoreArithmeticNs226 Φ c b' (e p 0)).integrable_integral_eq_of_tendsto_lem = 0 := by
  have h₁ := FilteredRingGrading.convex_measure_eq_lem_1062 (CoreArithmeticNs226 Φ c b' (e p 0)) (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b)
  rw [convex_measure_eq_lem_7700 Φ hc, convex_measure_eq_lem_2596, convex_measure_eq_lem_2596, convex_measure_eq_lem_4254] at h₁
  linarith
theorem convex_measure_le_lem_1874 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.convexMeasureDef_370 (primeDef_232 p 0 n) ξ = ξ) :
    tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, val_prod_le_lem_4⟩ := Φ.convex_measure_eq_lem_6174.convex_measure_eq_lem_5632 (addRightEmbedding m)
  have hc' : ConvexMeasureNs826.TensorLiouvilleNs98 c.toConvexMeasureNs2184 (ArtinGaloisStruct2 ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [val_prod_le_lem_4]
  have bound := fun n => (ex.convex_measure_le_lem_2370 hc' n).trans_eq (mul_comm _ _)
  refine convex_measure_le_lem_2738 (ξ := ξ) bound fun i => ?_
  rw [← convex_measure_eq_lem_7042 a' (primeDef_232 p 0 (i + m)), hm _ (Nat.le_add_left m i), convex_measure_eq_lem_4346 Φ hb' _ (matrix_linear_ne_zero_lem 0), convex_measure_eq_lem_7374,
    Equiv.swap_apply_left]
  rfl
theorem convex_measure_le_lem_3096 (hb' : ∀ g, a'.convexMeasureDef_370 g b' = b') : tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (e p 0)) (CoreArithmeticNs226 Φ c b' (e p 1)) ≤ 0 := by
  refine convex_measure_le_lem_1874 Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [convex_measure_eq_lem_4346 Φ hb' _ (matrix_linear_ne_zero_lem 1), convex_measure_eq_lem_7374, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem convex_measure_eq_lem_1446 {x x' : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hb : FilteredRingGrading.WittSubspacePointsNs4 x x' Φ.b) {v : ArtinGaloisStruct14 p}
    (hH : FilteredRingGrading.WittSubspacePointsNs4 x x' (Φ.H v)) : FilteredRingGrading.WittSubspacePointsNs4 (c.toConvexMeasureNs2184.convexMeasureDef_370 x) (c.toConvexMeasureNs2184.convexMeasureDef_370 x') (CoreArithmeticNs226 Φ c b' v) ∧
      tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' v) (c.toConvexMeasureNs2184.convexMeasureDef_370 x) = tensorLiouvilleDef_126 (Φ.H v) x - tensorLiouvilleDef_126 Φ.b x := by
  obtain ⟨o, -, k⟩ := convex_measure_prop_lem_1612 hc ho hb
  obtain ⟨k', e, -⟩ := convex_measure_eq_lem_402 c.toConvexMeasureNs2184 o hH
  refine ⟨o.convex_measure_eq_lem_6714 k' k, ?_⟩
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5322 Φ hc, convex_measure_eq_lem_500, convex_measure_eq_lem_500 x]
  exact congrArg (· - _) e

theorem convex_measure_le_lem_1816 [IsAlgClosed K] (hM : M.mass_2 = 1) (hl : X.IsMatrixLinearEqPred1266 0 Φ.H₀) (t : ℝ≥0) :
    zmodDef_400 (fun s => Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0) ^ 2 ≤ zmodDef_400 (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) ^ 2 +
      (p + 1) ^ 2 * (norm_integral_eq_of_measurable_lem Φ.b ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * t * tensorLiouvilleDef_126 Φ.b (X.f 0)) := by
  have l := (core_arithmetic_eq_lem_16966 X 0).symm
  have lb := (convex_measure_eq_lem_5002 Φ hl).symm
  have coreArithmeticDef_2504 := fun s : OnePoint (ZMod p) => (convex_measure_eq_lem_2166 Φ hl (matrix_linear_ne_zero_of_zmod_lem_20 s)).symm
  obtain ⟨o, coreArithmeticDef_352, kb'⟩ := convex_measure_prop_lem_1612 hc l lb
  have polynomialRingsDef_192 := fun s => convex_measure_eq_lem_1446 Φ hc l lb (coreArithmeticDef_2504 s)
  have core_arithmetic_prop_lem_698 := o.smul t
  have label : ∀ s, c.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0) =
      CoreArithmeticNs226 Φ c b' (absZmodDef_34 s) ⊞₂ (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b ⊞₂ t • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) := fun s => by
    rw [← core_arithmetic_prop_lem_698.convex_measure_eq_lem_1594 (o.convex_measure_eq_lem_2440 (polynomialRingsDef_192 s).1 t) (o.convex_measure_eq_lem_2440 coreArithmeticDef_352 t), convex_measure_eq_lem_7700 Φ hc, convex_measure_eq_lem_5672,
      convex_measure_eq_lem_6384]
    rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, (convex_measure_eq_lem_402 c.toConvexMeasureNs2184 o (coreArithmeticDef_2504 s)).2.1]
  have matrix_linear_eq_zero_lem_1342 : ∀ s, tensorLiouvilleDef_126 (CoreArithmeticNs226 Φ c b' (absZmodDef_34 s)) (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b ⊞₂ t • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) = 0 := fun s => by
    have h₁ : tensorLiouvilleDef_126 Φ.H₀ (X.h 0) = tensorLiouvilleDef_126 Φ.b (X.h 0) := by
      rw [l.symm.core_arithmetic_eq_lem_22350 hl, l.symm.core_arithmetic_eq_lem_22350 lb.symm, convex_measure_ne_zero_lem_66 Φ hl]
    rw [o.core_arithmetic_eq_lem_10374 coreArithmeticDef_352 (polynomialRingsDef_192 s).1 t, convex_measure_ne_zero_lem_58 Φ hc (matrix_linear_ne_zero_of_zmod_lem_20 s), (polynomialRingsDef_192 s).2,
      convex_measure_eq_lem_3642 Φ (convex_measure_eq_lem_6948 X) (matrix_linear_ne_zero_of_zmod_lem_20 s), h₁, sub_self, mul_zero, add_zero]
  have level : norm_integral_eq_of_measurable_lem (c.toConvexMeasureNs2184.convexMeasureDef_370 Φ.b ⊞₂ t • c.toConvexMeasureNs2184.convexMeasureDef_370 (X.h 0)) ^ 2 =
      norm_integral_eq_of_measurable_lem Φ.b ^ 2 + t ^ 2 * norm_integral_eq_of_measurable_lem (X.f 0) ^ 2 - 2 * t * tensorLiouvilleDef_126 Φ.b (X.f 0) := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, l.symm.witt_subspace_eq_of_matrix_zmod_lem,
      (convex_measure_eq_lem_402 c.toConvexMeasureNs2184 o lb).2.1, l.symm.core_arithmetic_eq_lem_22350 lb.symm]
    ring
  have split := convex_measure_eq_of_sum_zmod_lem_2 ((convex_measure_eq_lem_6134 c.toConvexMeasureNs2184).trans hM) (fun s => CoreArithmeticNs226 Φ c b' (absZmodDef_34 s))
    (core_arithmetic_prop_lem_698.box hc.matrix_linear_eq_lem_3368 (o.convex_measure_eq_lem_2440 coreArithmeticDef_352 t) (o.convex_measure_eq_lem_2440 kb' t))
    (fun s => core_arithmetic_prop_lem_698.core_arithmetic_prop_lem_1120 hc.matrix_linear_eq_lem_3368 (o.convex_measure_eq_lem_2440 coreArithmeticDef_352 t) (o.convex_measure_eq_lem_2440 kb' t) (o.convex_measure_eq_lem_2440 (polynomialRingsDef_192 s).1 t)
      (convex_measure_eq_lem_3040 Φ hc _)) (Finset.sum_eq_zero fun s _ => matrix_linear_eq_zero_lem_1342 s)
  have up := convex_measure_le_of_zmod_lem_152 hM c.toConvexMeasureNs2184 fun s => Φ.H (absZmodDef_34 s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => zmodDef_400 z ^ 2) (funext label)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
