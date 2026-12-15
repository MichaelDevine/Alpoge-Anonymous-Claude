module

public import Proofs.ConvexMeasure.ConvexMeasureNs1600ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart36
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34

theorem matrix_linear_eq_zero_lem_1260 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L}
    (h : ∀ t, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.step t)) y = 0) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) : tensorLiouvilleDef_126 x y = 0 := by
  rw [FilteredRingGrading.integrable_integral_le_lem_6]; simp [h, hy]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {Y : ConvexMeasureNs34 a} (Φ : TensorLiouvilleUltraNs Y 0)
def hat : M.F := Φ.H₀ ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0
theorem matrix_linear_eq_lem_11132 : ConvexMeasureNs1122 (Y.f 0) (Y.h 0) Φ.H₀ := by
  have h := Φ.abs_le_lem_984 0 (by norm_num)
  rw [defect] at h; exact le_antisymm (Y.matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 _) (by linarith)

theorem matrix_linear_eq_lem_2564 : ((p : ℝ) + 1) ^ 2 * norm_integral_eq_of_measurable_lem (hat Φ) ^ 2 = (p + 1) ^ 2 * Y.matrixLinearDef_20 -
    2 * p * (p + 1) * ((p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 + Φ.g) + p ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 := by
  have h : tensorLiouvilleDef_126 Φ.H₀ (Y.f 0) + tensorLiouvilleDef_126 Φ.H₀ (Y.h 0) = 0 := matrix_linear_eq_lem_11132 Φ
  rw [hat, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, Φ.convex_measure_le_lem_1690, Y.convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 0),
    eq_neg_of_add_eq_zero_right h, TensorLiouvilleUltraNs.g]
  push_cast; field_simp; ring

theorem matrix_linear_eq_of_zmod_lem_4 (s : OnePoint (ZMod p)) :
    a.convexMeasureDef_370 (polynomial_rings_eq_lem_944 p matrixLinearDef_636 (zmodZmodDef_80 s)) (hat Φ) =
      Φ.H (absZmodDef_34 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • Y.h 0 := by
  rw [hat, ConvexMeasureNs1594.convexMeasureDef_370, convex_measure_eq_lem_1150, convex_measure_eq_zero_lem_1064, ← ConvexMeasureNs1594.convexMeasureDef_370, ← ConvexMeasureNs1594.convexMeasureDef_370, Φ.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem 0), zmod_eq_lem_1164,
    Y.prop_fld_2368 _ _ (convex_measure_eq_lem_5268 0)]
  exact congrArg (fun φ => _ ⊞₂ _ • Y.H φ) (matrix_linear_eq_lem_11004 matrixLinearDef_636 _ (by simp [matrixLinearDef_636]))

variable {d : ConvexMeasureNs552 a b} {Y' : ConvexMeasureNs34 b} (hY : d.CoreArithmeticNs3616 Y Y')
include hY
theorem matrix_linear_eq_lem_9326 {u : N.F} (hu : FilteredRingGrading.WittSubspacePointsNs4 (Y'.f 0) (Y'.h 0) u) (h0 : tensorLiouvilleDef_126 u (Y'.h 0) = 0) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) u = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) u := by
  rw [hY.1, hY.2] at hu; rw [hY.2] at h0
  have ho : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (Y.f 0)) (d.convexMeasureDef_370 (Y.h 0)) := by rw [← hY.1, ← hY.2]; exact Y'.matrix_linear_eq_lem_3368
  have hp : tensorLiouvilleDef_126 Φ.H₀ (Y.f 0) + tensorLiouvilleDef_126 Φ.H₀ (Y.h 0) = 0 := matrix_linear_eq_lem_11132 Φ
  obtain ⟨-, e₁, e₂⟩ : _ ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 (Y.f 0)) = _ ∧
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (d.convexMeasureDef_370 (Y.h 0)) = _ :=
    convex_measure_eq_lem_402 d.toConvexMeasureNs2184 ho (Y.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.2 hp)
  have hu' : tensorLiouvilleDef_126 u (d.convexMeasureDef_370 (Y.f 0)) + tensorLiouvilleDef_126 u (d.convexMeasureDef_370 (Y.h 0)) = 0 := ho.convex_measure_iff_lem_44.1 hu
  rw [hat]
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht := (ho.smul t).symm
  have key := ht.convex_measure_le_lem_3684 (x := d.convexMeasureDef_370 Φ.H₀) (z := u)
    (ht.convex_measure_iff_lem_44.2 (by simp only [ConvexMeasureNs1122, convex_measure_eq_lem_5064]; linear_combination t * (e₁ + e₂ + hp)))
    (ht.convex_measure_iff_lem_44.2 (by simp only [ConvexMeasureNs1122, convex_measure_eq_lem_5064]; linear_combination t * hu'))
  have hb := convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (x := Φ.H₀) (y := t • Y.h 0) (by
    rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]; exact (congrArg _ e₂).le)
  rw [convex_measure_eq_lem_6384] at hb
  rw [show d.convexMeasureDef_370 (Φ.H₀ ⊞₂ t • Y.h 0) = d.convexMeasureDef_370 Φ.H₀ ⊞₂ t • d.convexMeasureDef_370 (Y.h 0) from hb, convex_measure_eq_lem_500, key,
    convex_measure_eq_lem_5064, h0, mul_zero, add_zero, convex_measure_eq_lem_500]

theorem matrix_linear_eq_lem_12554 {W : ConvexMeasureNs34 b} (hW : ConvexMeasureNs92 W Y') (i : ℕ) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (W.f (i + 1)) = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (W.f (i + 1)) := by
  have hn : (IsZmodEventuallyPred p 0) (e p (i + 1)) = 0 := by simp
  refine matrix_linear_eq_lem_9326 Φ hY (hW.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem _) (.inl hn)) ?_
  simpa only [hn, ↓reduceIte] using hW.integral_eq_lem_466 (convex_measure_eq_lem_5268 0) (matrix_linear_ne_zero_lem (i + 1))

theorem matrix_linear_eq_lem_8128 {W : ConvexMeasureNs34 b} (hW : ConvexMeasureNs92 W Y') (i : ℕ) :
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (W.h (i + 1)) = tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (W.h (i + 1)) := by
  have hn : (IsZmodEventuallyPred p (i + 1)) (e p 0) = 0 := by simp
  have hk := hW.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 (i + 1)) (.inl hn)
  refine matrix_linear_eq_lem_9326 Φ hY hk ?_
  have h := hW.symm.integral_eq_lem_466 (convex_measure_eq_lem_5268 (i + 1)) (matrix_linear_ne_zero_lem 0)
  simp only [hn, ↓reduceIte] at h
  have hp : tensorLiouvilleDef_126 (W.h (i + 1)) (Y'.f 0) + tensorLiouvilleDef_126 (W.h (i + 1)) (Y'.h 0) = 0 := Y'.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 hk
  rw [convex_measure_eq_lem_500] at h
  change tensorLiouvilleDef_126 (W.h (i + 1)) (Y'.f 0) = 0 at h
  linarith

theorem matrix_linear_le_lem_1090 : (p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 - Φ.g ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 (hat Φ)) (Y'.f 1) := by
  rw [matrix_linear_eq_lem_12554 Φ hY Y'.matrix_linear_eq_lem_12230 0, show Y'.f (0 + 1) = d.convexMeasureDef_370 (Y.f 1) from hY.F (matrix_linear_ne_zero_lem 1),
    ← Φ.convex_measure_eq_lem_3238]
  exact convex_measure_le_lem_2206 d.toConvexMeasureNs2184 _ _

omit hY
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hN : N.mass_2 = 1)
include hM in
theorem matrix_linear_le_lem_862 : (p ^ 2 + p + 1) * (Y.matrixLinearDef_20 - p * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2) ≤
    zmodDef_400 (zmodZmodDef_10 (b.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) (d.convexMeasureDef_370 (hat Φ))) ^ 2 := by
  refine (Φ.CombinatoricsGraphNs350.trans_eq (add_zero _)).trans (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _)
    ((convex_measure_le_of_zmod_lem_152 hM d.toConvexMeasureNs2184 _).trans_eq (congrArg zmodDef_400 (funext fun s => ?_))) 2)
  rw [zmodZmodDef_10, ConvexMeasureNs1594.convex_measure_eq_lem_7254, ← ConvexMeasureNs552.convex_measure_eq_lem_6662, matrix_linear_eq_of_zmod_lem_4]; rfl

variable {X : ConvexMeasureNs34 a} {X' : ConvexMeasureNs34 b} (hX : d.CoreArithmeticNs3616 X X') (B : ConvexMeasureNs1978 X')
  (hK : defect (X.f 2) (X.h 2) Φ.H₀ ≤ 0)
include hX hK in
theorem matrix_linear_eq_zero_lem_1288 (δ) : tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).f 1) = 0 ∧
    tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).h 1) = 0 := by
  have log_eventually_lem_8 := fun t => (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_eq_zero_lem_1116 hN 1 ((d.convexMeasureDef_370 Φ.H₀).step t) (fun v φ hφ h0 core_arithmetic_eq_lem_15176 => by
    have hu : zmodDef_72 matrixLinearDef_636 v ≠ 0 := fun h => core_arithmetic_eq_lem_15176 (by rw [← inj_eq_lem_268 matrixLinearDef_636, h, map_zero])
    have ho := X'.matrix_linear_eq_zero_lem_88 (hφ.matrixLinearDef_1534 matrixLinearDef_636) (d := zmodDef_72 matrixLinearDef_636 v) (by rwa [inj_eq_lem_268])
    rw [hX.F hu, hX.H (hφ.matrixLinearDef_1534 matrixLinearDef_636)] at ho
    show FilteredRingGrading.ConvexMeasureShiftNs2 (X'.F (zmodDef_72 matrixLinearDef_636 v)) (X'.H (matrixLinearDef_1534 matrixLinearDef_636 φ)) _
    rw [hX.F hu, hX.H (hφ.matrixLinearDef_1534 matrixLinearDef_636)]
    exact (convex_measure_eq_lem_402 d.toConvexMeasureNs2184 ho (Φ.convex_measure_eq_zero_lem_1104 hK hφ (h0 0 one_pos) core_arithmetic_eq_lem_15176).1).1 t)
    δ (e p 1) (IsZmodEventuallyPred p 1) (convex_measure_eq_lem_5268 1) (by simp) (by simp)
  exact ⟨matrix_linear_eq_zero_lem_1260 (fun t => (log_eventually_lem_8 t).1) (convex_measure_eq_zero_lem_364 _ (matrix_linear_ne_zero_lem 1)),
    matrix_linear_eq_zero_lem_1260 (fun t => (log_eventually_lem_8 t).2) (matrix_linear_eq_zero_lem_978 _ (convex_measure_eq_lem_5268 1))⟩

include hM in
theorem matrix_linear_le_lem_1300 (d : ConvexMeasureNs552 a b) (B₁ : ConvexMeasureNs1978 (X'.tensor_liouville_le_lem_2 matrixLinearDef_636)) (c) :
    convexMeasureDef_660 B₁ (zmodZmodDef_10 (b.comp (polynomial_rings_eq_lem_944 p matrixLinearDef_636)) (d.convexMeasureDef_370 (hat Φ))) c ≤
      p * ((p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g -
        norm_integral_eq_of_measurable_lem ((B₁.convex_measure_ne_zero_lem_166 c).f 0) ^ 2) := by
  rw [convex_measure_eq_lem_264, show norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 (hat Φ)) = norm_integral_eq_of_measurable_lem (hat Φ) from convex_measure_eq_lem_2442 d.toConvexMeasureNs2184 _]
  nlinarith [matrix_linear_le_lem_862 Φ hM (d := d), matrix_linear_eq_lem_2564 Φ, convex_measure_eq_lem_6568 hM Y]

variable {γ : ConvexMeasureNs884 (p := p)} (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 γ))
include hX hK hγ in
theorem matrix_linear_eq_lem_2536 : ConvexMeasureNs2 (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636) (d.convexMeasureDef_370 (hat Φ)) := by
  intro δ
  have h₀ := matrix_linear_eq_zero_lem_1288 Φ hN hX B hK δ
  simp only [ConvexMeasureNs1978.convex_measure_eq_lem_6600, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110] at h₀ ⊢
  exact ⟨(matrix_linear_eq_lem_12554 Φ hγ (B.convex_measure_eq_lem_100 δ γ) 1).trans h₀.1, (matrix_linear_eq_lem_8128 Φ hγ (B.convex_measure_eq_lem_100 δ γ) 1).trans h₀.2⟩

theorem matrix_linear_eq_lem_13996 (δ) : ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 δ).f 0 = (B.convex_measure_ne_zero_lem_166 δ).f 1 := by
  rw [ConvexMeasureNs1978.convex_measure_eq_lem_6600, convex_measure_eq_lem_6442]; rfl

include hγ in
theorem matrix_linear_eq_lem_5494 : γ.integralDef_32 B.m = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 -
    2 * (p + 1) * convex_measure_eq_lem_828 ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ) ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ.primePrimeDef_2) +
      2 * norm_integral_eq_of_measurable_lem (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 0) ^ 2 := by
  have hf : norm_integral_eq_of_measurable_lem (((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 γ).f 0) = norm_integral_eq_of_measurable_lem (Y.f 0) := by
    rw [matrix_linear_eq_lem_13996, matrix_linear_eq_lem_3124 _ (matrix_linear_ne_zero_lem 1), hγ.1]
    exact convex_measure_eq_lem_2442 d.toConvexMeasureNs2184 _
  have e : γ.integralDef_32 B.m =
      2 * ∫ μ, (((p : ℝ) + 1) / 2 * γ.1 μ - 1 * γ.primePrimeDef_2.1 μ) ^ 2 ∂B.m := by
    rw [ConvexMeasureNs884.integralDef_32, ← integral_const_mul]
    exact B.integral_eq_lem_408 fun μ hμ => by rw [convex_measure_eq_lem_3260 γ hμ]; ring
  have h := (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).integral_eq_lem_58 ((p + 1) / 2) 1 γ γ.primePrimeDef_2
  rw [ConvexMeasureNs1978.convex_measure_eq_lem_540] at h; rw [e, h]; simp only [convex_measure_eq_lem_828, convex_measure_eq_zero_lem_266, hf]; ring

include hM hN hX hK hγ
theorem matrix_linear_lt_lem_12 : Y.S ^ 2 = γ.integralDef_32 B.m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have mvpoly_poly_ideal_exists_lem_42 : Y.S ^ 2 ≤ γ.integralDef_32 B.m := by
    rw [← B.convex_measure_mem_lem_42 hN γ]
    exact pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_lem_1436 hM hγ) 2
  have h₁ := (matrix_linear_eq_lem_2536 Φ hN hX B hK hγ).convex_measure_le_lem_1978 hN γ
  have h₂ := matrix_linear_le_lem_1300 Φ hM d (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636) γ.primePrimeDef_2
  have h₃ := mul_le_mul_of_nonneg_left (matrix_linear_le_lem_1090 Φ hγ) (by positivity : (0 : ℝ) ≤ p + 1)
  have h₄ := matrix_linear_eq_lem_5494 hN B hγ
  rw [matrix_linear_eq_lem_13996 hN B γ] at h₁
  have h₅ := le_of_mul_le_mul_left (h₁.trans h₂) hp
  exact le_antisymm mvpoly_poly_ideal_exists_lem_42 (by linarith)

omit hγ in
theorem matrix_linear_le_lem_1084 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p B.m l) (hγ : d.CoreArithmeticNs3616 Y (B.convex_measure_ne_zero_lem_166 (.const l))) :
    norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ^ 2 ≤
            tensorLiouvilleDef_126 (d.convexMeasureDef_370 Φ.H₀) ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ∧
      norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2).f 1) ^ 2 =
        (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 4 + Y.S ^ 2 / 2 - (p + 1) * Φ.g := by
  have hS := matrix_linear_lt_lem_12 Φ hM hN hX B hK hγ
  have hx := matrix_linear_eq_lem_5494 hN B hγ
  have hI := matrix_linear_le_lem_1090 Φ hγ
  rw [← matrix_linear_eq_lem_13996 hN B] at hI
  have hl' : IsPrimeAbsZmodEqZeroPred p (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).m l := by rwa [ConvexMeasureNs1978.convex_measure_eq_lem_540]
  have hcap := matrix_linear_le_lem_1300 Φ hM d (B.tensor_liouville_le_lem_2 hN matrixLinearDef_636) (ConvexMeasureNs884.const l).primePrimeDef_2
  have e := ((matrix_linear_eq_lem_2536 Φ hN hX B hK hγ).convex_measure_eq_zero_lem_638 hN hl'
    (E := (p + 1) * norm_integral_eq_of_measurable_lem (Y.f 0) ^ 2 / 2 - Φ.g -
      convex_measure_eq_lem_828 ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 (.const l)) ((B.tensor_liouville_le_lem_2 hN matrixLinearDef_636).convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2)) (by linarith)
    (hcap.trans_eq (by rw [hS, hx]; ring)))
  rw [matrix_linear_eq_lem_13996 hN B, matrix_linear_eq_lem_12554 Φ hγ (B.convex_measure_eq_lem_100 (ConvexMeasureNs884.const l).primePrimeDef_2 _) 0] at e
  rw [matrix_linear_eq_lem_13996 hN B] at hx
  exact ⟨e.1, by rw [hS, hx]; linear_combination (-(p : ℝ) - 1) * e.2⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1600
