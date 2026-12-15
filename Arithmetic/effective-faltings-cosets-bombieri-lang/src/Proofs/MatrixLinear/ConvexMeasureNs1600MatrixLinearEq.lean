module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart10
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

theorem matrix_linear_eq_zero_lem_1260 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (h : ∀ t, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step t)) y = 0)
    (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : tensorLiouvilleDef_126 x y = 0 := by
  simp [FilteredRingGrading.integrable_integral_le_lem_6 x y, h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {Y : ConvexMeasureNs34 a} (Φ : TensorLiouvilleUltraNs Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem matrix_linear_eq_lem_11132 : ConvexMeasureNs1122 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h₁ := Φ.abs_le_lem_984 0 (by norm_num)
  have h₂ := Y.matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 Φ.H₀
  rw [defect] at h₁
  exact le_antisymm h₂ (by linarith)
theorem matrix_linear_eq_lem_2564 : ((p : ℝ) + 1) ^ 2 * norm_integral_eq_of_measurable_lem (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.matrixLinearDef_20 -
    2 * p * (p + 1) * ((p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 := by
  have h : tensorLiouvilleDef_126 Φ.H₀ (Y.h 0) = -tensorLiouvilleDef_126 Φ.H₀ (Y.f 0) := eq_neg_of_add_eq_zero_right (matrix_linear_eq_lem_11132 Φ)
  rw [hat, convex_measure_le_lem_3988, Φ.convex_measure_le_lem_1690, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, h, Y.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0), TensorLiouvilleUltraNs.g]
  push_cast
  field_simp
  ring
theorem matrix_linear_eq_of_zmod_lem_4 (s : OnePoint (ZMod p)) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (zmodZmodDef_80 s)) (hat Φ) = Φ.H (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  have h₁ := Φ.prop_fld_2368 (zmodZmodDef_80 s) _ (matrix_linear_ne_zero_lem 0)
  have h₂ := Y.prop_fld_2368 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (zmodZmodDef_80 s)) _ (convex_measure_eq_lem_5268 0)
  rw [zmod_eq_lem_1164] at h₁
  rw [show _ ∘ₗ _ = _ from matrix_linear_eq_lem_11004 matrixLinearDef_636 (zmodZmodDef_80 s) (n := 0) (by simp)] at h₂
  rw [← h₁]
  conv_rhs => rw [h, ← h₂]
  rw [hat, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150, convex_measure_eq_zero_lem_1064]
  rfl

variable {d : ConvexMeasureNs552 a b} {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y')
include hY
theorem matrix_linear_eq_lem_9326 {u : N.F} (hu : FilteredRingGrading.WittSubspacePointsNs4 (Y'.f 0) (Y'.h 0) u) (h0 : tensorLiouvilleDef_126 u (Y'.h 0) = 0) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) u = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) u := by
  have h₁ := convex_measure_eq_lem_402 d.toConvexMeasureNs2184 hY.polynomial_rings_prop_lem_2038 ((Y.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (matrix_linear_eq_lem_11132 Φ))
  have h₂ : d.convexMeasureDef_370 (hat Φ) = d.convexMeasureDef_370 Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y'.h 0 := by
    rw [hY.2, hat, ConvexMeasureNs552.convexMeasureDef_370, convex_measure_eq_lem_5672, convex_measure_eq_lem_6384]
    · rfl
    · rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h₁.2.2]
  have h₃ : FilteredRingGrading.WittSubspacePointsNs4 (Y'.f 0) (Y'.h 0) (d.convexMeasureDef_370 Φ.H₀) := by rw [hY.1, hY.2]; exact h₁.1
  have matrix_linear_eq_lem_3368 : Y'.h 0 ⊞₂ Y'.f 0 = 0 := (convex_measure_eq_lem_5090 _ _).trans Y'.matrix_linear_eq_lem_3368
  rw [convex_measure_eq_lem_500, h₂, ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 _) ((ConvexMeasureNs1122.symm ((Y'.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h₃)).abs_eq_lem_10 _)
    ((ConvexMeasureNs1122.symm ((Y'.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hu)).abs_eq_lem_10 _), convex_measure_eq_lem_5064, h0, mul_zero, add_zero, convex_measure_eq_lem_500]
theorem matrix_linear_eq_lem_12554 {W : ConvexMeasureNs34 b} (hW : ConvexMeasureNs92 W Y') (i : ℕ) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (W.f (i + 1)) = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (W.f (i + 1)) :=
  matrix_linear_eq_lem_9326 Φ hY (hW.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem _) (.inl (by simp)))
    ((hW.integral_eq_lem_466 (convex_measure_eq_lem_5268 0) (matrix_linear_ne_zero_lem _)).trans (by simp))
theorem matrix_linear_eq_lem_8128 {W : ConvexMeasureNs34 b} (hW : ConvexMeasureNs92 W Y') (i : ℕ) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (W.h (i + 1)) = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (W.h (i + 1)) := by
  refine matrix_linear_eq_lem_9326 Φ hY (hW.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 _) (.inl (by simp)))
    (hW.matrix_linear_eq_zero_of_lin_indep_zmod_lem (convex_measure_eq_lem_5268 _) (convex_measure_eq_lem_5268 0) (LinearIndependent.pair_iff.2 fun s t h => ⟨?_, ?_⟩))
  · simpa using LinearMap.congr_fun h (e p (i + 1))
  · simpa using LinearMap.congr_fun h (e p 0)
theorem matrix_linear_le_lem_1090 : (p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 - Φ.g ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (Y'.f 1) := by
  rw [matrix_linear_eq_lem_12554 Φ hY Y'.matrix_linear_eq_lem_12230 0, ← Φ.convex_measure_eq_lem_3238, show Y'.f (0 + 1) = _ from hY.F (matrix_linear_ne_zero_lem 1)]
  exact convex_measure_le_lem_2206 _ _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1)
include hM in
theorem matrix_linear_le_lem_862 : (p ^ 2 + p + 1) * (Y.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2) ≤
    zmodDef_400 (zmodZmodDef_10 (b.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) (d.convexMeasureDef_370 (hat Φ))) ^ 2 := by
  have h₁ := convex_measure_le_of_zmod_lem_152 hM d.toConvexMeasureNs2184 fun s => Φ.H (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
  have h₂ : zmodZmodDef_10 (b.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) (d.convexMeasureDef_370 (hat Φ)) =
      fun s => d.toConvexMeasureNs2184.convexMeasureDef_370 (Φ.H (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0) := funext fun s => by
    rw [zmodZmodDef_10, ConvexMeasureNs1594.convex_measure_eq_lem_7254, ← d.convex_measure_eq_lem_6662, matrix_linear_eq_of_zmod_lem_4, ConvexMeasureNs552.convexMeasureDef_370]
  rw [h₂]
  exact (Φ.CombinatoricsGraphNs350.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h₁ 2)

variable {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (hX : d.CoreArithmeticNs3616 X X') (B : ConvexMeasureNs1978 X')
  (hK : defect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem matrix_linear_eq_zero_lem_1288 (δ) : tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).f 1) = 0 ∧
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).h 1) = 0 := by
  have log_eventually_lem_8 := fun t => (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_eq_zero_lem_1116 hN 1 ((d.convexMeasureDef_370 Φ.H₀).step t) (fun v φ hφ h0 core_arithmetic_eq_lem_15176 => by
    have hv' : zmodDef_72 matrixLinearDef_636 v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (by rw [← inj_eq_lem_268 matrixLinearDef_636, h, map_zero])
    have matrix_linear_eq_lem_3368 := X'.matrix_linear_eq_zero_lem_88 (hφ.matrixLinearDef_1534 matrixLinearDef_636) (d := zmodDef_72 matrixLinearDef_636 v) (by rwa [inj_eq_lem_268])
    change FilteredRingGrading.ConvexMeasureShiftNs2 (X'.F (zmodDef_72 matrixLinearDef_636 v)) (X'.H (matrixLinearDef_1534 matrixLinearDef_636 φ)) _
    rw [hX.F hv', hX.H (hφ.matrixLinearDef_1534 matrixLinearDef_636)] at matrix_linear_eq_lem_3368 ⊢
    exact (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 matrix_linear_eq_lem_3368 (Φ.convex_measure_eq_zero_lem_1104 hK hφ (h0 0 one_pos) core_arithmetic_eq_lem_15176).1).1 t) δ (e p 1) (IsZmodEventuallyPred p 1)
    (convex_measure_eq_lem_5268 1) (fun i hi => by simp [hi.ne']) (by simp)
  exact ⟨matrix_linear_eq_zero_lem_1260 (fun t => (log_eventually_lem_8 t).1) (convex_measure_eq_zero_lem_364 _ (matrix_linear_ne_zero_lem 1)),
    matrix_linear_eq_zero_lem_1260 (fun t => (log_eventually_lem_8 t).2) (matrix_linear_eq_zero_lem_978 _ (convex_measure_eq_lem_5268 1))⟩

include hM in
theorem matrix_linear_le_lem_1300 (d : ConvexMeasureNs552 a b) (B₁ : ConvexMeasureNs1978 (X'.tensor_liouville_le_lem_2 matrixLinearDef_636)) (c) :
    convexMeasureDef_660 B₁ (zmodZmodDef_10 (b.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) (d.convexMeasureDef_370 (hat Φ))) c ≤ p * ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 -
      (p + 1) * Φ.g - norm_integral_eq_of_measurable_lem ((B₁.convex_measure_ne_zero_lem_166 c).f 0) ^ 2) := by
  have h₁ := matrix_linear_le_lem_862 Φ (d := d) hM
  rw [convex_measure_eq_lem_264, show norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 (hat Φ)) = _ from convex_measure_eq_lem_2442 _ _, matrix_linear_eq_lem_2564]
  rw [convex_measure_eq_lem_6568 hM] at h₁ ⊢
  linarith

variable {γ : ConvexMeasureNs884 (p := p)} (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 γ))
include hX hK hγ in
theorem matrix_linear_eq_lem_2536 : ConvexMeasureNs2 (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636) (d.convexMeasureDef_370 (hat Φ)) := fun δ => by
  have h := matrix_linear_eq_zero_lem_1288 Φ hN hX B hK δ
  rw [B.convex_measure_eq_lem_6600, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110] at h ⊢
  exact ⟨(matrix_linear_eq_lem_12554 Φ hγ (B.convex_measure_eq_lem_100 δ γ) 1).trans h.1, (matrix_linear_eq_lem_8128 Φ hγ (B.convex_measure_eq_lem_100 δ γ) 1).trans h.2⟩
theorem matrix_linear_eq_lem_13996 (δ) : ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).f 0 = (B.convex_measure_ne_zero_lem_166 δ).f 1 := by rw [B.convex_measure_eq_lem_6600, convex_measure_eq_lem_6442]; rfl
include hγ in
theorem matrix_linear_eq_lem_5494 : γ.integralDef_32 B.m = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * convex_measure_eq_lem_828 ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ) ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ.primePrimeDef_2) +
      2 * norm_integral_eq_of_measurable_lem (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 0) ^ 2 := by
  have h : norm_integral_eq_of_measurable_lem (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ).f 0) = norm_integral_eq_of_measurable_lem (Y.f 0) := by
    rw [matrix_linear_eq_lem_13996, f, hγ.F (matrix_linear_ne_zero_lem 1), ← Y.matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem 1)]
    exact convex_measure_eq_lem_2442 _ _
  rw [← B.convex_measure_eq_lem_540 hN matrixLinearDef_636, ← (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_mem_lem_42 hN, ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_eq_lem_4942 hN γ).eq,
    convex_measure_eq_lem_4760 ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_eq_lem_100 _ _), h]
  ring

include hM hN hX hK hγ
theorem matrix_linear_lt_lem_12 : Y.S ^ 2 = γ.integralDef_32 B.m := by
  refine le_antisymm ?_ ?_
  · rw [← B.convex_measure_mem_lem_42 hN]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_1436 hM hγ) 2
  · have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h₁ := le_of_mul_le_mul_left
      (((matrix_linear_eq_lem_2536 Φ hN hX B hK hγ).convex_measure_le_lem_1978 hN γ).trans (matrix_linear_le_lem_1300 Φ hM d (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636) γ.primePrimeDef_2)) hp
    have h₂ := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_1090 Φ hγ) (show (0 : ℝ) ≤ p + 1 by positivity)
    rw [← matrix_linear_eq_lem_13996 hN] at h₂
    rw [matrix_linear_eq_lem_5494 hN B hγ]
    linarith

omit hγ in
theorem matrix_linear_le_lem_1084 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 (.const l))) :
    norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ^ 2 ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ∧
      norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ^ 2 =
        (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hx := (matrix_linear_lt_lem_12 Φ hM hN hX B hK hγ).trans (matrix_linear_eq_lem_5494 hN B hγ)
  have h := (matrix_linear_eq_lem_2536 Φ hN hX B hK hγ).convex_measure_eq_zero_lem_638 hN (l := l) (by rwa [B.convex_measure_eq_lem_540])
    (E := (p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 - Φ.g -
      convex_measure_eq_lem_828 ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 (.const l)) ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2))
    (by rw [matrix_linear_eq_lem_13996 hN B (.const l)]; linarith [matrix_linear_le_lem_1090 Φ hγ])
    ((matrix_linear_le_lem_1300 Φ hM d _ _).trans_eq (by rw [hx]; ring))
  rw [matrix_linear_eq_lem_13996, matrix_linear_eq_lem_12554 Φ hγ (B.convex_measure_eq_lem_100 _ _) 0] at h
  rw [matrix_linear_eq_lem_13996] at hx
  exact ⟨h.1, by linear_combination -hx / 2 - (p + 1) * h.2⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
