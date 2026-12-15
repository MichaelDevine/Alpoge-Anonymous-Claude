module

public import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart10
import Proofs.ConvexMeasure.ConvexMeasureNs1874ConvexMeasureEq
import Proofs.MatrixLinear.ConvexMeasureNs1600MatrixLinearEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1874

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {d : ConvexMeasureNs552 a b} {X Y : ConvexMeasureNs34 a}
  {X' : ConvexMeasureNs34 b} (Φ : TensorLiouvilleUltraNs Y 0) {B : ConvexMeasureNs1978 X'} {γ : ConvexMeasureNs884 (p := p)}

theorem convex_measure_eq_lem_1858 {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y') :
    d.convexMeasureDef_370 Φ.matrixLinearDef_486 = d.convexMeasureDef_370 Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.h 0 := by
  have h := convex_measure_eq_lem_402 d.toConvexMeasureNs2184 hY.polynomial_rings_prop_lem_2038 (TensorLiouvilleUltraNs.ConvexMeasureNs1696.convex_measure_ne_zero_lem_6 Φ Φ.abs_le_lem_984).1
  rw [hY.2, TensorLiouvilleUltraNs.matrixLinearDef_486, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_5672, convex_measure_eq_lem_6384]
  rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h.2.2]
theorem convex_measure_eq_lem_3030 {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y') :
    d.convexMeasureDef_370 Φ.sig = d.convexMeasureDef_370 Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • Y'.V' := by
  obtain ⟨h₁, h₂⟩ := convex_measure_eq_lem_4500 hY
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 Y.V) (d.convexMeasureDef_370 Y.V') := h₁.symm ▸ h₂.symm ▸ Y'.matrix_linear_ne_zero_lem_712
  have h := convex_measure_eq_lem_402 d.toConvexMeasureNs2184 matrix_linear_eq_lem_3368 Φ.convex_measure_eventually_lem_52.1
  rw [← h₂, TensorLiouvilleUltraNs.sig, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_5672, convex_measure_eq_lem_6384]
  rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h.2.2]

variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1)
include hN in
theorem convex_measure_prop_lem_1678 (hX : d.CoreArithmeticNs3616 X X') (hK : Φ.ConvexMeasureNs1696 X 0) (B : ConvexMeasureNs1978 X') (i : ℕ) :
    ConvexMeasureNs724 B (i + 1) (d.convexMeasureDef_370 Φ.b) := fun δ => by
  have log_eventually_lem_8 := fun t => (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).polynomial_rings_prop_lem_2038 hN ((d.convexMeasureDef_370 Φ.b).step t) (fun v φ hφ core_arithmetic_eq_lem_15176 => by
    have matrix_linear_eq_lem_3368 := convex_measure_prop_lem_1418 X' hφ core_arithmetic_eq_lem_15176
    change FilteredRingGrading.ConvexMeasureShiftNs2 (X'.F (zmodDef_72 matrixLinearDef_636 v)) (X'.H (matrixLinearDef_1534 matrixLinearDef_636 φ)) _
    rw [hX.F (convex_measure_ne_zero_lem_124 matrixLinearDef_636 (convex_measure_ne_zero_lem_196 core_arithmetic_eq_lem_15176)), hX.H (hφ.matrixLinearDef_1534 matrixLinearDef_636)] at matrix_linear_eq_lem_3368 ⊢
    exact (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 matrix_linear_eq_lem_3368 ((hK.convex_measure_ne_zero_lem_6 Φ).2 v φ hφ core_arithmetic_eq_lem_15176).1).1 t) δ (e p i) (IsZmodEventuallyPred p i)
    (convex_measure_eq_lem_5268 i) (by simp)
  simp only [B.convex_measure_eq_lem_6600, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110, zmod_eq_lem_886] at log_eventually_lem_8
  exact ⟨fun t => by rw [FilteredRingGrading.ConvexMeasureShiftNs2, (log_eventually_lem_8 t).1, (log_eventually_lem_8 t).2, add_zero],
    ConvexMeasureNs1600.matrix_linear_eq_zero_lem_1260 (fun t => (log_eventually_lem_8 t).1) (convex_measure_eq_zero_lem_364 _ (matrix_linear_ne_zero_lem _))⟩

include hM in
theorem convex_measure_eq_lem_6190 {P : N.F} (h0 : tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.b) P = 0) (h₁ : norm_integral_eq_of_measurable_lem P ^ 2 ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) P)
    (h₂ : norm_integral_eq_of_measurable_lem P ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = Y.S ^ 2 / 2 ∧ d.convexMeasureDef_370 Φ.H₀ = d.convexMeasureDef_370 Φ.b ⊞₂ P ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) = tensorLiouvilleDef_126 Φ.H₀ Φ.b := by
  have hH : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 Φ.H₀) ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 + Y.S ^ 2 := by
    rw [ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, Φ.convex_measure_le_lem_1690, convex_measure_eq_lem_6568 hM]
  have hw : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 Φ.b ⊞₂ P) ^ 2 = norm_integral_eq_of_measurable_lem Φ.b ^ 2 + norm_integral_eq_of_measurable_lem P ^ 2 := by
    rw [convex_measure_le_lem_3988, h0, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_2442, mul_zero, add_zero]
  have hb : tensorLiouvilleDef_126 Φ.H₀ Φ.b = norm_integral_eq_of_measurable_lem Φ.b ^ 2 := convex_measure_eq_zero_lem_1040 Φ (matrix_linear_ne_zero_lem 0)
  have h₃ : tensorLiouvilleDef_126 Φ.H₀ Φ.b ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) := convex_measure_le_lem_2206 _ _ _
  have h₄ := convex_measure_le_lem_3684 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) P
  have h₅ := Φ.convex_measure_eq_lem_5212
  have h₆ := Φ.convex_measure_le_lem_1856 hM
  have eq : d.convexMeasureDef_370 Φ.H₀ = d.convexMeasureDef_370 Φ.b ⊞₂ P := convex_measure_eq_lem_4748 (by linarith) (by linarith)
  rw [← eq] at hw
  rw [← eq, convex_measure_eq_zero_lem_266] at h₄
  exact ⟨by linarith, eq, by linarith⟩

omit [IsAlgClosed K] in
theorem IsMvpolyPolyEqPred34 {u : N.F} (h₁ : ConvexMeasureNs724 B 1 u) :
    u ⊞₂ (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).V' =
      u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.convex_measure_ne_zero_lem_166 γ).h 0 ⊞₂ B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 := by
  set t := ((p : ℝ≥0) + 1) / 2
  have hl := (convex_measure_ne_lem B γ zero_ne_one).smul t
  have o := (core_arithmetic_eq_lem_16966 (B.convex_measure_ne_zero_lem_166 γ) 1).symm
  have h_step_hyp_18344 := core_arithmetic_eq_lem_16966 (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2) 1
  have polynomialRingsDef_192 := o.convex_measure_eq_lem_2440 (abs_eq_lem_1456 (B.convex_measure_eq_lem_100 γ.primePrimeDef_2 γ) 1 1).symm t
  have polynomial_rings_prop_lem_2038 : ∀ {v}, ConvexMeasureNs724 B 1 v → _ := fun h => o.convex_measure_eq_lem_2440 (h γ).1.symm t
  rw [← convex_measure_le_lem_1916, V', convex_measure_eq_lem_5054, ← (o.smul t).convex_measure_eq_lem_1594 ((o.smul t).convex_measure_eq_lem_6714 (polynomial_rings_prop_lem_2038 h₁) polynomialRingsDef_192) (polynomial_rings_prop_lem_2038 hl),
    ← (o.smul t).convex_measure_eq_lem_1594 (polynomial_rings_prop_lem_2038 (h₁.box hl)) polynomialRingsDef_192, convex_measure_eq_lem_5090 _ (t • (B.convex_measure_ne_zero_lem_166 γ).h 0),
    ← h_step_hyp_18344.convex_measure_eq_lem_1594 (hl _).1 (h₁ _).1, convex_measure_eq_lem_5090 (t • (B.convex_measure_ne_zero_lem_166 γ).h 0)]

include hM hN in
theorem convex_measure_prop_lem_290 (hX : d.CoreArithmeticNs3616 X X') (hK : Φ.ConvexMeasureNs1696 X 0) (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 γ))
    (h₁ : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1) ^ 2 ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1))
    (h₂ : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1) ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g) :
    norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = Y.S ^ 2 / 2 ∧ d.convexMeasureDef_370 Φ.H₀ = d.convexMeasureDef_370 Φ.b ⊞₂ (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1 ∧
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 Φ.b) = tensorLiouvilleDef_126 Φ.H₀ Φ.b ∧ d.convexMeasureDef_370 Φ.sig = d.convexMeasureDef_370 Φ.matrixLinearDef_486 ⊞₂ B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 ∧
      ∀ δ i, 1 ≤ i → (B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 i (d.convexMeasureDef_370 Φ.matrixLinearDef_486) ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.matrixLinearDef_486) ((B.convex_measure_ne_zero_lem_166 δ).f i) = 0 := by
  have hb := convex_measure_prop_lem_1678 Φ hN hX hK B
  obtain ⟨e₁, e₂, e₃⟩ := convex_measure_eq_lem_6190 Φ hM (hb 0 γ.primePrimeDef_2).2 h₁ h₂
  have e₄ := convex_measure_eq_lem_1858 Φ hγ
  refine ⟨e₁, e₂, e₃, by rw [convex_measure_eq_lem_3030 Φ hγ, e₂, e₄, IsMvpolyPolyEqPred34 (hb 0)], fun δ i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact e₄ ▸ (hb i).box ((convex_measure_ne_lem B γ (Nat.succ_ne_zero i).symm).smul _) δ

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs818
