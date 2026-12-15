module
public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs34Part2
import Proofs.MatrixLinear.CoreArithmeticNs3196TwoCoreArithmeticEq
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs3196
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : ConvexMeasureNs826.{0} K}
variable {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} {c : ConvexMeasureNs1594 (MatrixLinearNs2728 p) P}
structure ConvexMeasureNs1212 (a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M) (F : ArtinGaloisStruct14 p → M.F) (H : PolynomialRingsNs232 p → M.F) : Prop where
  prop_fld_178 : ∀ (g : MatrixLinearNs2728 p) d, d ≠ 0 → a.convexMeasureDef_370 g (F d) = F (g.1 d)
  prop_fld_2368 : ∀ (g : MatrixLinearNs2728 p) φ, MatrixLinearNs2146 p φ → a.convexMeasureDef_370 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  convex_measure_eq_lem_2454 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  convex_measure_ne_zero_lem_106 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).integrable_integral_eq_of_tendsto_lem = 0
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (F (e p 0)) (H (IsZmodEventuallyPred p 0))
  prop_fld_870 : tensorLiouvilleDef_126 (F (e p 0)) (F (e p 1)) = 0
  prop_fld_1788 : tensorLiouvilleDef_126 (F (e p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  prop_fld_784 : tensorLiouvilleDef_126 (H (IsZmodEventuallyPred p 0)) (H (IsZmodEventuallyPred p 1)) = 0
  convex_measure_eq_of_lin_indep_zmod_lem_2 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  prop_fld_2308 : H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) ⊞₂ H (IsZmodEventuallyPred p 1) = H (IsZmodEventuallyPred p 0) ⊞₂ H (IsZmodEventuallyPred p 1)
def ConvexMeasureNs1212.convexMeasureDef_638 {F H} (h : ConvexMeasureNs1212 a F H) : ConvexMeasureNs34 a := { h with F := F, H := H }
def ConvexMeasureNs552.WittSubspacePointsNs4 (d : ConvexMeasureNs552 a b) (X : ConvexMeasureNs34 a) : Prop := FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (X.f 0)) (d.convexMeasureDef_370 (X.h 0))
def ConvexMeasureNs552.CoreArithmeticNs3616 (d : ConvexMeasureNs552 a b) (X : ConvexMeasureNs34 a) (Y : ConvexMeasureNs34 b) : Prop :=
  Y.f 0 = d.convexMeasureDef_370 (X.f 0) ∧ Y.h 0 = d.convexMeasureDef_370 (X.h 0)
namespace ConvexMeasureNs34
variable {X Y Z : ConvexMeasureNs34 a}
private theorem convex_measure_eq_lem_5192 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X; cases Y; simp only [ConvexMeasureNs34.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem convex_measure_eq_lem_5848 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : ConvexMeasureNs1212 a (fun d => t • X.F d) fun φ => t • X.H φ
    where
  prop_fld_178 g d hd := by rw [core_arithmetic_eq_lem_14476, X.prop_fld_178 g d hd]
  prop_fld_2368 g φ hφ := by rw [core_arithmetic_eq_lem_14476, X.prop_fld_2368 g φ hφ]
  convex_measure_eq_lem_2454 c d hc := by rw [X.convex_measure_eq_lem_2454 c d hc]
  convex_measure_ne_zero_lem_106 c φ hc := by rw [X.convex_measure_ne_zero_lem_106 c φ hc]
  mean := by rw [FilteredRingGrading.integral_le_lem_12, X.mean, mul_zero]
  matrix_linear_eq_lem_3368 := X.matrix_linear_eq_lem_3368.smul t
  prop_fld_870 := by rw [convex_measure_le_lem_1476, X.prop_fld_870, mul_zero]
  prop_fld_1788 := by rw [convex_measure_le_lem_1476, X.prop_fld_1788, mul_zero]
  prop_fld_784 := by rw [convex_measure_le_lem_1476, X.prop_fld_784, mul_zero]
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, X.convex_measure_eq_of_lin_indep_zmod_lem_2]
  prop_fld_2308 := by rw [← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, X.prop_fld_2308]
def smul (t : ℝ≥0) (X : ConvexMeasureNs34 a) : ConvexMeasureNs34 a := (convex_measure_eq_lem_5848 t X).convexMeasureDef_638
instance : SMul ℝ≥0 (ConvexMeasureNs34 a) := ⟨smul⟩
@[simp] theorem convex_measure_eq_lem_4114 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem convex_measure_eq_lem_880 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem convex_measure_eq_lem_6476 (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs1212 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  prop_fld_178 g d hd := by rw [core_arithmetic_eq_lem_24402, X.prop_fld_178 g d hd, Y.prop_fld_178 g d hd]
  prop_fld_2368 g φ hφ := by rw [core_arithmetic_eq_lem_24402, X.prop_fld_2368 g φ hφ, Y.prop_fld_2368 g φ hφ]
  convex_measure_eq_lem_2454 c d hc := by rw [X.convex_measure_eq_lem_2454 c d hc, Y.convex_measure_eq_lem_2454 c d hc]
  convex_measure_ne_zero_lem_106 c φ hc := by rw [X.convex_measure_ne_zero_lem_106 c φ hc, Y.convex_measure_ne_zero_lem_106 c φ hc]
  mean := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, X.mean, Y.mean, add_zero]
  matrix_linear_eq_lem_3368 := Y.matrix_linear_eq_lem_3368.box X.matrix_linear_eq_lem_3368 h.1 h.2.1
  prop_fld_870 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 (abs_lt_lem_34 X.matrix_linear_eq_lem_12230 0 1) (abs_lt_lem_34 h.symm 0 1)
    (abs_lt_lem_34 h 0 1) (abs_lt_lem_34 Y.matrix_linear_eq_lem_12230 0 1) X.prop_fld_870 (core_arithmetic_eq_zero_lem_212 h zero_ne_one) (core_arithmetic_eq_zero_lem_212 h.symm
        zero_ne_one) Y.prop_fld_870
  prop_fld_1788 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1) (abs_eq_zero_lem_130 h.symm 0 1)
    (abs_eq_zero_lem_130 h 0 1) (abs_eq_zero_lem_130 Y.matrix_linear_eq_lem_12230 0 1) X.prop_fld_1788 (core_arithmetic_eq_zero_lem_464 h zero_ne_one) (core_arithmetic_eq_zero_lem_464 h.symm
        zero_ne_one) Y.prop_fld_1788
  prop_fld_784 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368.symm Y.matrix_linear_eq_lem_3368.symm h.2.1.symm (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1).symm
    (abs_eq_zero_lem_130 h.symm 0 1).symm (abs_eq_zero_lem_130 h 0 1).symm (abs_eq_zero_lem_130 Y.matrix_linear_eq_lem_12230 0 1).symm X.prop_fld_784
    (core_arithmetic_eq_zero_lem_766 h zero_ne_one) (core_arithmetic_eq_zero_lem_766 h.symm zero_ne_one) Y.prop_fld_784
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by
    rw [core_arithmetic_eq_lem_2620 h (convex_measure_eq_lem_5268 0) (u := e p 0 + e p 1) (by simp) (matrix_linear_ne_zero_lem 1) (by simp),
        X.convex_measure_eq_of_lin_indep_zmod_lem_2,
      Y.convex_measure_eq_of_lin_indep_zmod_lem_2, ← core_arithmetic_eq_lem_2620 h (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) (matrix_linear_ne_zero_lem 1) (by simp)]
  prop_fld_2308 := by
    rw [core_arithmetic_eq_lem_8586 h core_arithmetic_eq_lem_8044 (u := e p 0) (by simp) (convex_measure_eq_lem_5268 1) (by simp),
        X.prop_fld_2308,
      Y.prop_fld_2308, ← core_arithmetic_eq_lem_8586 h (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) (convex_measure_eq_lem_5268 1) (by simp)]
def box (X Y : ConvexMeasureNs34 a) (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs34 a := (convex_measure_eq_lem_6476 h).convexMeasureDef_638
@[simp] theorem convex_measure_eq_lem_2142 (h : ConvexMeasureNs92 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem convex_measure_eq_lem_4072 (h : ConvexMeasureNs92 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def ConvexMeasureNs1172 (X Y Z : ConvexMeasureNs34 a) : Prop := ConvexMeasureNs92 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : ConvexMeasureNs34 a) : Prop := ∃ Y, ConvexMeasureNs1172 X Y Z
theorem convex_measure_eq_lem_3594 (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs1172 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem convex_measure_eq_lem_6456 (X : ConvexMeasureNs34 a) :
    ConvexMeasureNs1212 (a.comp (tau_2 p)) (fun d => X.H (zmodDef_334 d))
      fun φ => open Classical in if MatrixLinearNs2146 p φ then X.F (matrixLinearDef_976 φ) else 0 where
  prop_fld_178 g d hd := by
    rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem_766 hd)]; exact congrArg X.H (matrix_linear_eq_lem_4044 g d)
  prop_fld_2368 g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.IsAbsZmodEqPred2 g), ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem_390 hφ), matrix_linear_eq_lem_8864 g hφ]
  convex_measure_eq_lem_2454 c d hc := by rw [matrix_linear_eq_of_zmod_lem_158, X.convex_measure_ne_zero_lem_106 c _ hc]
  convex_measure_ne_zero_lem_106 c φ hc := by
    by_cases hφ : MatrixLinearNs2146 p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, zmod_eq_lem_392 hc hφ, X.convex_measure_eq_lem_2454 c _ hc]
    · rw [if_neg (mt (zmod_iff_lem_20 hc).1 hφ), if_neg hφ]
  mean := by rw [zmod_eq_lem_1004]; exact X.matrix_linear_eq_zero_lem_978 (convex_measure_eq_lem_5268 0)
  matrix_linear_eq_lem_3368 := by rw [zmod_eq_lem_1004, if_pos (convex_measure_eq_lem_5268 0), matrix_linear_eq_lem_8736]; exact X.matrix_linear_eq_lem_3368.symm
  prop_fld_870 := by rw [zmod_eq_lem_1004, zmod_eq_lem_1004]; exact X.prop_fld_784
  prop_fld_1788 := by rw [zmod_eq_lem_1004, if_pos (convex_measure_eq_lem_5268 1), matrix_linear_eq_lem_8736,
      convex_measure_eq_lem_500];  exact core_arithmetic_eq_zero_lem_464 X.matrix_linear_eq_lem_12230 one_ne_zero
  prop_fld_784 := by rw [if_pos (convex_measure_eq_lem_5268 0), if_pos (convex_measure_eq_lem_5268 1), matrix_linear_eq_lem_8736,
      matrix_linear_eq_lem_8736];  exact X.prop_fld_870
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by rw [core_arithmetic_eq_lem_16370, zmod_eq_lem_1004, zmod_eq_lem_1004]; exact X.prop_fld_2308
  prop_fld_2308 := by
    rw [if_pos core_arithmetic_eq_lem_8044, if_pos (convex_measure_eq_lem_5268 1), if_pos (convex_measure_eq_lem_5268 0),
        zmod_iff_lem_2, matrix_linear_eq_lem_8736,
      matrix_linear_eq_lem_8736]
    exact X.convex_measure_eq_of_lin_indep_zmod_lem_2
def det_sum_exists_lem (X : ConvexMeasureNs34 a) : ConvexMeasureNs34 (a.comp (tau_2 p)) := (convex_measure_eq_lem_6456 X).convexMeasureDef_638
theorem convex_measure_eq_lem_6536 (X : ConvexMeasureNs34 a) (d) : X.det_sum_exists_lem.F d = X.H (zmodDef_334 d) := rfl
theorem convex_measure_eq_lem_5948 (X : ConvexMeasureNs34 a) {φ} (h : MatrixLinearNs2146 p φ) : X.det_sum_exists_lem.H φ = X.F (matrixLinearDef_976 φ) := if_pos h
private theorem matrix_linear_eq_zero_lem_426 (X : ConvexMeasureNs34 a) {φ} (h : ¬MatrixLinearNs2146 p φ) : X.det_sum_exists_lem.H φ = 0 := if_neg h
@[simp] theorem convex_measure_eq_lem_1302 (X : ConvexMeasureNs34 a) (i) : X.det_sum_exists_lem.f i = X.h i := congrArg X.H (zmod_eq_lem_1004 i)
@[simp] theorem convex_measure_eq_lem_6280 (X : ConvexMeasureNs34 a) (i) : X.det_sum_exists_lem.h i = X.f i :=
  (convex_measure_eq_lem_5948 X (convex_measure_eq_lem_5268 i)).trans (congrArg X.F (matrix_linear_eq_lem_8736 i))
theorem convex_measure_eq_lem_5832 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) :
    ConvexMeasureNs1212 (a.comp (polynomial_rings_eq_lem_944 p ι)) (fun d => X.F (zmodDef_72 ι d)) fun φ => X.H (matrixLinearDef_1534 ι φ) := by
  obtain ⟨g, core_arithmetic_eq_lem_15176, hφ⟩ := core_arithmetic_mem_lem_204 (p := p) ι
  exact
  { prop_fld_178 := fun g d hd => by
      rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ ((map_ne_zero_iff _ (inj_eq_lem_320 ι)).2 hd), matrix_linear_eq_lem_5276]
    prop_fld_2368 := fun g φ hφ => by rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254,
                  X.prop_fld_2368 _ _ (hφ.matrixLinearDef_1534 ι)]; exact congrArg X.H (matrix_linear_mem_lem_342 ι g φ)
    convex_measure_eq_lem_2454 := fun c d hc => by rw [map_smul, X.convex_measure_eq_lem_2454 c _ hc]
    convex_measure_ne_zero_lem_106 := fun c φ hc => by rw [core_arithmetic_exists_of_zmod_lem_6, X.convex_measure_ne_zero_lem_106 c _ hc]
    mean := by rw [matrix_linear_eq_lem_4856]; exact X.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_lem _)
    matrix_linear_eq_lem_3368 := by rw [matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5900]; exact core_arithmetic_eq_lem_16966 X _
    prop_fld_870 := by rw [matrix_linear_eq_lem_4856, matrix_linear_eq_lem_4856]; exact core_arithmetic_eq_zero_lem_212 X.matrix_linear_eq_lem_12230 (ι.injective.ne zero_ne_one)
    prop_fld_1788 := by rw [matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5900]; exact core_arithmetic_eq_zero_lem_464 X.matrix_linear_eq_lem_12230 (ι.injective.ne zero_ne_one)
    prop_fld_784 := by rw [matrix_linear_eq_lem_5900, matrix_linear_eq_lem_5900]; exact core_arithmetic_eq_zero_lem_766 X.matrix_linear_eq_lem_12230 (ι.injective.ne zero_ne_one)
    convex_measure_eq_of_lin_indep_zmod_lem_2 := by
      rw [← core_arithmetic_eq_lem_15176 _ (by simp), ← core_arithmetic_eq_lem_15176 (e p 1) (by simp), ← core_arithmetic_eq_lem_15176 (e p 0) (by simp),
          ← X.prop_fld_178 g _ core_arithmetic_ne_zero_lem_300,
        ← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), ← X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.convex_measure_eq_of_lin_indep_zmod_lem_2]
    prop_fld_2308 := by
      rw [← hφ _ (by simp), ← hφ (IsZmodEventuallyPred p 1) (by simp), ← hφ (IsZmodEventuallyPred p 0) (by simp),
        ← X.prop_fld_2368 g _ core_arithmetic_eq_lem_8044, ← X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 1),
            ← X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0), ← core_arithmetic_eq_lem_24402,
        ← core_arithmetic_eq_lem_24402, X.prop_fld_2308] }
def tensor_liouville_le_lem_2 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) : ConvexMeasureNs34 (a.comp (polynomial_rings_eq_lem_944 p ι)) := (convex_measure_eq_lem_5832 X ι).convexMeasureDef_638
@[simp] theorem convex_measure_eq_lem_6442 (X : ConvexMeasureNs34 a) (ι i) : (X.tensor_liouville_le_lem_2 ι).f i = X.f (ι i) := congrArg X.F (matrix_linear_eq_lem_4856 ι i)
@[simp] theorem convex_measure_eq_lem_1110 (X : ConvexMeasureNs34 a) (ι i) : (X.tensor_liouville_le_lem_2 ι).h i = X.h (ι i)
    := congrArg X.H (matrix_linear_eq_lem_5900 ι i)
theorem convex_measure_eq_lem_5982 (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) :
    ConvexMeasureNs1212 b (fun v => d.convexMeasureDef_370 (X.F v)) fun φ => d.convexMeasureDef_370 (X.H φ) := by
  have k := fun {z} (hz : X.IsMatrixLinearEqPred1266 0 z) => convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h hz
  exact
  { prop_fld_178 := fun g v core_arithmetic_eq_lem_15176 => by rw [← d.convex_measure_eq_lem_6662, X.prop_fld_178 g v core_arithmetic_eq_lem_15176]
    prop_fld_2368 := fun g φ hφ => by rw    [← d.convex_measure_eq_lem_6662, X.prop_fld_2368 g φ hφ]
    convex_measure_eq_lem_2454 := fun c v hc => by       rw [X.convex_measure_eq_lem_2454 c v hc]
    convex_measure_ne_zero_lem_106 := fun c φ hc => by       rw [X.convex_measure_ne_zero_lem_106 c φ hc]
    mean := (convex_measure_eq_lem_2596 d.toConvexMeasureNs2184      _).trans X.mean
    matrix_linear_eq_lem_3368 := h
    prop_fld_870 := (convex_measure_eq_lem_500 _ _).trans    ((k (abs_lt_lem_34 X.matrix_linear_eq_lem_12230 0 1)).2.1.trans ((convex_measure_eq_lem_500 _ _).trans
        X.prop_fld_870))
    prop_fld_1788 := (convex_measure_eq_lem_500 _ _).trans    ((k (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1)).2.1.trans ((convex_measure_eq_lem_500 _ _).trans
        X.prop_fld_1788))
    prop_fld_784 := (convex_measure_eq_lem_500 _ _).trans    ((k (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1)).2.2.trans ((convex_measure_eq_lem_500 _ _).trans
        X.prop_fld_784))
    convex_measure_eq_of_lin_indep_zmod_lem_2 := by
      rw [convex_measure_eq_lem_5090, ← core_arithmetic_eq_lem_21252          d h (convex_measure_eq_lem_5268 0) (v := e p 0 + e p 1) (by simp)
        (X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18            (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem 1) (.inl (by simp))),
            convex_measure_eq_lem_5090 (d.convexMeasureDef_370 _),
        ← core_arithmetic_eq_lem_21252 d h (convex_measure_eq_lem_5268        0) (core_arithmetic_ne_zero_lem_466 0) (abs_lt_lem_34 X.matrix_linear_eq_lem_12230 0 1),
            convex_measure_eq_lem_5090 _ (X.F _),
        X.convex_measure_eq_of_lin_indep_zmod_lem_2, convex_measure_eq_lem_5090]
    prop_fld_2308 := by
      rw [convex_measure_eq_lem_5090, ← core_arithmetic_eq_lem_23264          d h core_arithmetic_eq_lem_8044 (v := e p 0) (by simp)
        (X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_30            core_arithmetic_eq_lem_8044 (by simp) (convex_measure_eq_lem_5268 1) (.inl (by simp))),
        convex_measure_eq_lem_5090 (d.convexMeasureDef_370 _),
            ← core_arithmetic_eq_lem_23264 d h             (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1),
        convex_measure_eq_lem_5090 _ (X.H _), X.prop_fld_2308, convex_measure_eq_lem_5090] }
def map (X : ConvexMeasureNs34 a) (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) : ConvexMeasureNs34 b := (convex_measure_eq_lem_5982 d h).convexMeasureDef_638
theorem convex_measure_eq_lem_1840 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : i.core_arithmetic_le_of_poly_lem_2.WittSubspacePointsNs4 X :=
  (convex_measure_eq_lem_2072 i.hom (i.matrixLinearDef_900 Unit)).2 X.matrix_linear_eq_lem_3368
def convexMeasureDef_358 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) : ConvexMeasureNs34 b := X.map i.core_arithmetic_le_of_poly_lem_2 (convex_measure_eq_lem_1840 i X)
@[simp] theorem convex_measure_eq_lem_7578 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) (v) : (X.convexMeasureDef_358 i).F v = i.convexMeasureDef_370 (X.F v) := rfl
@[simp] theorem convex_measure_eq_lem_6004 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) (φ) : (X.convexMeasureDef_358 i).H φ = i.convexMeasureDef_370 (X.H φ) := rfl
theorem convex_measure_eq_lem_5780 (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) : d.CoreArithmeticNs3616 X (X.map d h) := ⟨rfl, rfl⟩
theorem convex_measure_eq_lem_382 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : i.core_arithmetic_le_of_poly_lem_2.CoreArithmeticNs3616 X (X.convexMeasureDef_358 i) := ⟨rfl, rfl⟩
theorem convex_measure_eq_lem_7336 (i : ConvexMeasureNs142 a b) (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).convexMeasureDef_358 i = t • X.convexMeasureDef_358 i :=
  convex_measure_eq_lem_5192 (fun _ => convex_measure_eq_zero_lem_1064 i.hom (i.matrixLinearDef_900 Unit) t _) fun _ => convex_measure_eq_zero_lem_1064 i.hom (i.matrixLinearDef_900 Unit) t _
theorem convex_measure_eq_lem_4028 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : X.det_sum_exists_lem.convexMeasureDef_358 (i.tensor_liouville_le_lem_2 (tau_2 p)) = (X.convexMeasureDef_358 i).det_sum_exists_lem
    := by
  refine convex_measure_eq_lem_5192 (fun _ => rfl) fun φ => ?_
  by_cases hφ : MatrixLinearNs2146 p φ
  · rw [convex_measure_eq_lem_6004, convex_measure_eq_lem_5948 _ hφ, convex_measure_eq_lem_5948 _ hφ, convex_measure_eq_lem_7578]; rfl
  · rw [convex_measure_eq_lem_6004, matrix_linear_eq_zero_lem_426 _ hφ, matrix_linear_eq_zero_lem_426 _ hφ]; exact convex_measure_eq_zero_lem_734 _ _
theorem convex_measure_eq_lem_4168 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).det_sum_exists_lem = t • X.det_sum_exists_lem := by
  refine convex_measure_eq_lem_5192 (fun _ => rfl) fun φ => ?_
  by_cases hφ : MatrixLinearNs2146 p φ
  · rw [convex_measure_eq_lem_880, convex_measure_eq_lem_5948 _ hφ, convex_measure_eq_lem_5948 _ hφ]; rfl
  · rw [convex_measure_eq_lem_880, matrix_linear_eq_zero_lem_426 _ hφ, matrix_linear_eq_zero_lem_426 _ hφ, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
theorem convex_measure_eq_lem_480 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (ι) : (t • X).tensor_liouville_le_lem_2 ι = t • X.tensor_liouville_le_lem_2 ι := rfl
theorem ConvexMeasureNs92.smul (h : ConvexMeasureNs92 X Y) (s t : ℝ≥0) : ConvexMeasureNs92 (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.IsMatrixLinearEqPred1266 0 z) => Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem ConvexMeasureNs1172.sum_eq_lem_4 (h : ConvexMeasureNs1172 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem ConvexMeasureNs1172.mvpoly_poly_coeff_eventually_lem (h : ConvexMeasureNs1172 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.sum_eq_lem_4.F (matrix_linear_ne_zero_lem i)
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_26 (h : ConvexMeasureNs1172 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.sum_eq_lem_4.H (convex_measure_eq_lem_5268 i)
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_1940 (h : ConvexMeasureNs1172 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.mvpoly_poly_coeff_eventually_lem, convex_measure_eq_lem_5090 (X.f i), (core_arithmetic_eq_lem_16966 X i).convex_measure_eq_lem_4070 (abs_lt_lem_34 h.1.symm i i)],
    by rw [h.convex_measure_eq_lem_26, convex_measure_eq_lem_5090 (X.h i), (core_arithmetic_eq_lem_16966 X i).symm.convex_measure_eq_lem_4070 (abs_eq_zero_lem_130 h.1.symm i i).symm]⟩
theorem ConvexMeasureNs1172.convex_measure_eq_lem_100 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) : ConvexMeasureNs92 Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.mvpoly_poly_coeff_eventually_lem]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.1 hY.1
  · rw [h.convex_measure_eq_lem_26]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.1 hY.2.1
  · rw [h.mvpoly_poly_coeff_eventually_lem]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.2.1 hY.2.2.1
  · rw [h.convex_measure_eq_lem_26]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.2.2 hY.2.2.2
theorem ConvexMeasureNs1172.convex_measure_eq_lem_5748 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z W) : ConvexMeasureNs92 Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.convex_measure_eq_lem_1940 0).1]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.1 hX.2.1
  · rw [(h.convex_measure_eq_lem_1940 0).2]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.1 hX.1
  · rw [(h.convex_measure_eq_lem_1940 1).1]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.2.1 hX.2.2.2
  · rw [(h.convex_measure_eq_lem_1940 1).2]; exact W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.2.2 hX.2.2.1
theorem ConvexMeasureNs1172.symm (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs1172 Y X Z := ⟨h.1.symm, by rw [h.2.1, convex_measure_eq_lem_5090],
    by rw [h.2.2, convex_measure_eq_lem_5090]⟩
theorem ConvexMeasureNs1172.F (h : ConvexMeasureNs1172 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.sum_eq_lem_4.F hd
theorem ConvexMeasureNs1172.H (h : ConvexMeasureNs1172 X Y Z) {φ} (hφ : MatrixLinearNs2146 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.sum_eq_lem_4.H hφ
theorem ConvexMeasureNs1172.convex_measure_eq_lem_6218 (h : ConvexMeasureNs1172 X Y Z) (s) : Z.convex_measure_eq_lem_6218 s = X.convex_measure_eq_lem_6218 s ⊞₂ Y.convex_measure_eq_lem_6218 s := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6218, h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s),
    core_arithmetic_eq_lem_13936 h.1 (matrix_linear_ne_zero_of_zmod_lem_20 s) (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_iff_of_zmod_lem_2.2 rfl), convex_measure_eq_lem_5054]
theorem ConvexMeasureNs1172.convex_measure_eq_lem_828 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) :
    convex_measure_eq_lem_828 Z W = convex_measure_eq_lem_828 X W + convex_measure_eq_lem_828 Y W := by
  show tensorLiouvilleDef_126 (Z.f 0) (W.f 0) = tensorLiouvilleDef_126 (X.f 0) (W.f 0) + tensorLiouvilleDef_126 (Y.f 0) (W.f 0)
  rw [h.2.1, convex_measure_eq_lem_500, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_5946 hX.1 hY.1, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (W.f 0)]
theorem ConvexMeasureNs1172.convex_measure_eq_lem_10 (h : ConvexMeasureNs1172 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.convex_measure_eq_lem_1940 0
theorem ConvexMeasureNs1172.smul (h : ConvexMeasureNs1172 X Y Z) (t : ℝ≥0) : ConvexMeasureNs1172 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, convex_measure_eq_lem_5054]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, convex_measure_eq_lem_5054]; rfl⟩
theorem convex_measure_eq_lem_674 (X : ConvexMeasureNs34 a) (s t : ℝ≥0) : ConvexMeasureNs1172 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.matrix_linear_eq_lem_12230.smul s t, (convex_measure_mem_lem_142 s t _).symm, (convex_measure_mem_lem_142 s t _).symm⟩
theorem convex_measure_eq_lem_6080 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (s) : (t • X).convex_measure_eq_lem_6218 s = t • X.convex_measure_eq_lem_6218 s := by
  unfold ConvexMeasureNs34.convex_measure_eq_lem_6218
  rw [convex_measure_eq_lem_4114, convex_measure_eq_lem_880, ← convex_measure_eq_lem_5054, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem convex_measure_eq_lem_70 (s t : ℝ≥0) (X : ConvexMeasureNs34 a) : s • t • X = (s * t) • X :=
  convex_measure_eq_lem_5192 (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem convex_measure_eq_lem_98 (X : ConvexMeasureNs34 a) : (1 : ℝ≥0) • X = X :=
  convex_measure_eq_lem_5192 (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.convex_measure_eq_lem_100 (h : Le X Y) : ConvexMeasureNs92 X Y :=
  h.elim fun _ hW => (hW.convex_measure_eq_lem_100 X.matrix_linear_eq_lem_12230 hW.1.symm).symm
theorem Le.core_arithmetic_eq_lem_114 (X : ConvexMeasureNs34 a) : Le X X := by
  have := convex_measure_eq_lem_674 X 1 0
  rw [add_zero, ConvexMeasureNs34.convex_measure_eq_lem_98] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : ConvexMeasureNs92 X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : ConvexMeasureNs92 B X := hB.convex_measure_eq_lem_5748 (hA.convex_measure_eq_lem_100 X.matrix_linear_eq_lem_12230 hA.1.symm) hc.symm
  have hAB : ConvexMeasureNs92 A B := hA.convex_measure_eq_lem_5748 hBX.symm hB.1
  refine ⟨A.box B hAB, ((convex_measure_eq_lem_3594 hAB).convex_measure_eq_lem_100 hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1594 hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_1594 hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem convex_measure_eq_lem_1682 (X : ConvexMeasureNs34 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := convex_measure_eq_lem_674 X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem ConvexMeasureNs92.det_sum_exists_lem (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs92 X.det_sum_exists_lem Y.det_sum_exists_lem := by
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266]
  simp only [convex_measure_eq_lem_1302, convex_measure_eq_lem_6280]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem ConvexMeasureNs92.tensor_liouville_le_lem_2 (h : ConvexMeasureNs92 X Y) (ι) : ConvexMeasureNs92 (X.tensor_liouville_le_lem_2 ι) (Y.tensor_liouville_le_lem_2 ι) := by
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266]
  simp only [convex_measure_eq_lem_6442, convex_measure_eq_lem_1110]
  exact ⟨abs_lt_lem_34 h _ _, abs_eq_zero_lem_130 h _ _, abs_lt_lem_34 h _ _, abs_eq_zero_lem_130 h _ _⟩
theorem Le.det_sum_exists_lem (h : Le X Y) : Le X.det_sum_exists_lem Y.det_sum_exists_lem :=
  h.elim fun W hW => ⟨W.det_sum_exists_lem, hW.1.det_sum_exists_lem, by rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_1302, convex_measure_eq_lem_1302]; exact hW.2.2,
    by rw [convex_measure_eq_lem_6280, convex_measure_eq_lem_6280, convex_measure_eq_lem_6280]; exact hW.2.1⟩
private theorem convex_measure_iff_lem_360 (i : ConvexMeasureNs142 a b) : ConvexMeasureNs92 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) ↔ ConvexMeasureNs92 X Y := by
  simp only [ConvexMeasureNs92, IsMatrixLinearEqPred1266, f, h, convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_prop_lem_716]
theorem Le.convexMeasureDef_358 (h : Le X Y) (i : ConvexMeasureNs142 a b) : Le (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.convexMeasureDef_358 i, (convex_measure_iff_lem_360 i).2 hW.1,
      by show i.convexMeasureDef_370 (Y.f 0) = i.convexMeasureDef_370 (X.f 0) ⊞₂ i.convexMeasureDef_370 (W.f 0); rw [hW.2.1]; exact convex_measure_eq_lem_1150 _ _ _ _,
    by show i.convexMeasureDef_370 (Y.h 0) = i.convexMeasureDef_370 (X.h 0) ⊞₂ i.convexMeasureDef_370 (W.h 0); rw [hW.2.2]; exact convex_measure_eq_lem_1150 _ _ _ _⟩
theorem convex_measure_iff_lem_234 (i : ConvexMeasureNs142 a b) : ConvexMeasureNs92 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) ↔ ConvexMeasureNs92 X Y := convex_measure_iff_lem_360 i
theorem matrix_zmod_exists_lem_12 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) (s) : (X.convexMeasureDef_358 i).convex_measure_eq_lem_6218 s = i.convexMeasureDef_370 (X.convex_measure_eq_lem_6218 s) := by
  unfold ConvexMeasureNs34.convex_measure_eq_lem_6218
  simp only [convex_measure_eq_lem_7578, convex_measure_eq_lem_6004, ConvexMeasureNs142.convexMeasureDef_370, convex_measure_eq_zero_lem_1064, convex_measure_eq_lem_1150]
private def IsMatrixDetZmodExistsPred : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem zmod_ne_zero_lem_48 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ zmodDef_334 (absZmodDef_34 s) = c • absZmodDef_42 (IsMatrixDetZmodExistsPred (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [IsMatrixDetZmodExistsPred, Matrix.GeneralLinearGroup.mkOfDetNeZero, absZmodDef_34, absZmodDef_42, zmod_eq_lem_1004]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [IsMatrixDetZmodExistsPred, Matrix.GeneralLinearGroup.mkOfDetNeZero, absZmodDef_34, absZmodDef_42, zmod_eq_lem_1004]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [IsMatrixDetZmodExistsPred, Matrix.GeneralLinearGroup.mkOfDetNeZero, absZmodDef_34, absZmodDef_42]
      simp [ht, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, zmod_eq_lem_1004, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem matrix_linear_eq_of_zmod_lem_6 (s : OnePoint (ZMod p)) : IsMatrixDetZmodExistsPred (p := p) • IsMatrixDetZmodExistsPred (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, IsMatrixDetZmodExistsPred,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem zmod_ne_zero_lem_26 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ matrixLinearDef_976 (absZmodDef_42 s) = c • absZmodDef_34 (IsMatrixDetZmodExistsPred (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := zmod_ne_zero_lem_48 (IsMatrixDetZmodExistsPred (p := p) • s)
  rw [matrix_linear_eq_of_zmod_lem_6] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← matrix_linear_ne_zero_lem_380 (matrix_linear_ne_zero_of_zmod_lem_20 (IsMatrixDetZmodExistsPred • s)), h, zmod_eq_lem_392 hc (matrix_linear_eq_of_zmod_lem_28 s),
      inv_smul_smul₀ hc]
theorem matrix_zmod_exists_lem_16 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) s, X.det_sum_exists_lem.convex_measure_eq_lem_6218 s = X.convex_measure_eq_lem_6218 (γ • s) := by
  refine ⟨IsMatrixDetZmodExistsPred, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := zmod_ne_zero_lem_48 (p := p) s
  obtain ⟨c', hc', hH⟩ := zmod_ne_zero_lem_26 (p := p) s
  unfold ConvexMeasureNs34.convex_measure_eq_lem_6218
  rw [convex_measure_eq_lem_6536, convex_measure_eq_lem_5948 X (matrix_linear_eq_of_zmod_lem_28 s), hF, hH, X.convex_measure_ne_zero_lem_106 c _ hc, X.convex_measure_eq_lem_2454 c' _ hc', convex_measure_eq_lem_5090]
private theorem convex_measure_eq_of_tendsto_lem_16 (X : ℕ → ConvexMeasureNs34 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    ConvexMeasureNs1212 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have artinGaloisDef_74 := fun {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (core_arithmetic_eq_of_tendsto_lem_10 hx core_arithmetic_eq_lem_15176).choose_spec.1⟩
  have coreArithmeticDef_228 := fun {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) =>
    tendsto_nhds_limUnder ⟨_, (core_arithmetic_eq_of_tendsto_lem_14 hx' hφ).choose_spec.1⟩
  exact
  { prop_fld_178 := fun g d hd => tendsto_nhds_unique (((cont_exists_lem_12 a g).tendsto _).comp (artinGaloisDef_74 hd))
      ((artinGaloisDef_74 (by simpa using hd)).congr fun n => ((X n).prop_fld_178 g d hd).symm)
    prop_fld_2368 := fun g φ hφ => tendsto_nhds_unique (((cont_exists_lem_12 a g).tendsto _).comp (coreArithmeticDef_228 hφ))
      ((coreArithmeticDef_228 (hφ.IsAbsZmodEqPred2 g)).congr fun n => ((X n).prop_fld_2368 g φ hφ).symm)
    convex_measure_eq_lem_2454 := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).convex_measure_eq_lem_2454 c d hc)
    convex_measure_ne_zero_lem_106 := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).convex_measure_ne_zero_lem_106 c φ hc)
    mean := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_2104]
      exact core_arithmetic_eq_zero_of_tendsto_lem tendsto_const_nhds (artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)) fun n => (FilteredRingGrading.convex_measure_eq_lem_2104 _).trans
          (X n).mean
    matrix_linear_eq_lem_3368 := tendsto_nhds_unique (tendsto_eq_lem_238 (artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)) (coreArithmeticDef_228 (convex_measure_eq_lem_5268 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).matrix_linear_eq_lem_3368)
    prop_fld_870 := core_arithmetic_eq_zero_of_tendsto_lem (artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)) (artinGaloisDef_74 (matrix_linear_ne_zero_lem 1)) fun n => (X n).prop_fld_870
    prop_fld_1788 := core_arithmetic_eq_zero_of_tendsto_lem (artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)) (coreArithmeticDef_228 (convex_measure_eq_lem_5268 1)) fun n => (X n).prop_fld_1788
    prop_fld_784 := core_arithmetic_eq_zero_of_tendsto_lem (coreArithmeticDef_228 (convex_measure_eq_lem_5268 0)) (coreArithmeticDef_228 (convex_measure_eq_lem_5268 1)) fun n => (X n).prop_fld_784
    convex_measure_eq_of_lin_indep_zmod_lem_2 := tendsto_nhds_unique (tendsto_eq_lem_238 (artinGaloisDef_74 core_arithmetic_ne_zero_lem_300) (artinGaloisDef_74 (matrix_linear_ne_zero_lem 1)))
      ((tendsto_eq_lem_238 (artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)) (artinGaloisDef_74 (matrix_linear_ne_zero_lem 1))).congr fun n => (X n).convex_measure_eq_of_lin_indep_zmod_lem_2.symm)
    prop_fld_2308 := tendsto_nhds_unique (tendsto_eq_lem_238 (coreArithmeticDef_228 core_arithmetic_eq_lem_8044) (coreArithmeticDef_228 (convex_measure_eq_lem_5268 1)))
      ((tendsto_eq_lem_238 (coreArithmeticDef_228 (convex_measure_eq_lem_5268 0)) (coreArithmeticDef_228 (convex_measure_eq_lem_5268 1))).congr fun n => (X n).prop_fld_2308.symm)
          }
theorem tendsto_eq_lem_416 (X : ℕ → ConvexMeasureNs34 a) (hc : ∀ m n,
    ConvexMeasureNs92 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : ConvexMeasureNs34 a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, ConvexMeasureNs92 (X n) W) → ConvexMeasureNs92 Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [core_arithmetic_ne_zero_lem_806 (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(convex_measure_eq_of_tendsto_lem_16 X hx hx').convexMeasureDef_638, hf, hh, fun W hW => core_arithmetic_prop_of_tendsto_lem_10 hf hh hW⟩
theorem Le.convex_measure_prop_of_tendsto_lem_14 {X Y : ℕ → ConvexMeasureNs34 a} {X' Y' : ConvexMeasureNs34 a} (h : ∀ n, Le (X n) (Y n))
    (h_step_hyp_30444 : ∀ m n, ConvexMeasureNs92 (X m) (X n)) (hXY : ∀ m n, ConvexMeasureNs92 (X m) (Y n)) (h_step_hyp_18690 : ∀ m n,
        ConvexMeasureNs92 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have matrix_linear_eq_zero_of_norm_lem_2 := (tendsto_eq_lem_238 hY.1 hX.2).congr fun n => ((hD n).convex_measure_eq_lem_10.1).symm
  have mvpolyPolyDef_720 := (tendsto_eq_lem_238 hY.2 hX.1).congr fun n => ((hD n).convex_measure_eq_lem_10.2).symm
  set L := (convex_measure_eq_of_tendsto_lem_16 D matrix_linear_eq_zero_of_norm_lem_2 mvpolyPolyDef_720).convexMeasureDef_638
  have SchemesCurvesNs922 : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := matrix_linear_eq_zero_of_norm_lem_2.limUnder_eq
  have SchemesCurvesNs64 : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := mvpolyPolyDef_720.limUnder_eq
  have hYX : ConvexMeasureNs92 Y' X' :=
    core_arithmetic_prop_of_tendsto_lem_10 hY.1 hY.2 fun n => (core_arithmetic_prop_of_tendsto_lem_10 hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, core_arithmetic_prop_of_tendsto_lem_10 hX.1 hX.2 fun n => (core_arithmetic_prop_of_tendsto_lem_10 (SchemesCurvesNs922 ▸ matrix_linear_eq_zero_of_norm_lem_2) (SchemesCurvesNs64 ▸ mvpolyPolyDef_720) fun m =>
    (hD m).convex_measure_eq_lem_5748 (h_step_hyp_30444 m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [SchemesCurvesNs922, convex_measure_eq_lem_5090, X'.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 hYX.1.symm]
  · rw [SchemesCurvesNs64, convex_measure_eq_lem_5090, X'.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 hYX.2.1]
theorem convex_measure_eq_lem_3956 (Q : MatrixLinearNs2836 a) (Q' : MatrixLinearNs2836 (a.comp (tau_2 p))) (h : FilteredRingGrading.ConvexMeasureShiftNs (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : tensorLiouvilleDef_126 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : ConvexMeasureNs34 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, MatrixLinearNs2146 p φ → X.H φ = Q'.F (matrixLinearDef_976 φ) := by
  classical
  have m : ConvexMeasureNs1212 a Q.F fun φ => if MatrixLinearNs2146 p φ then Q'.F (matrixLinearDef_976 φ) else 0 :=
  { prop_fld_178 := Q.prop_fld_178, convex_measure_eq_lem_2454 := Q.convex_measure_eq_lem_2454, mean := Q.mean, prop_fld_870 := Q.prop_fld_870, convex_measure_eq_of_lin_indep_zmod_lem_2 := Q.convex_measure_eq_of_lin_indep_zmod_lem_2
    prop_fld_2368 := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.IsAbsZmodEqPred2 g), ← matrix_linear_eq_lem_8864 g hφ, ← Q'.prop_fld_178 _ _ (matrix_linear_ne_zero_lem_390 hφ),
          ConvexMeasureNs1594.convex_measure_eq_lem_7254,
        matrix_linear_eq_lem_12294]
    convex_measure_ne_zero_lem_106 := fun c φ hc => by
      by_cases hφ : MatrixLinearNs2146 p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, zmod_eq_lem_392 hc hφ, Q'.convex_measure_eq_lem_2454 c _ hc]
      · rw [if_neg (mt (zmod_iff_lem_20 hc).1 hφ), if_neg hφ]
    matrix_linear_eq_lem_3368 := by rw [if_pos (convex_measure_eq_lem_5268 0), matrix_linear_eq_lem_8736]; exact h
    prop_fld_1788 := by rw [if_pos (convex_measure_eq_lem_5268 1), matrix_linear_eq_lem_8736]; exact h'
    prop_fld_784 := by rw [if_pos (convex_measure_eq_lem_5268 0), if_pos (convex_measure_eq_lem_5268 1), matrix_linear_eq_lem_8736,
        matrix_linear_eq_lem_8736];  exact Q'.prop_fld_870
    prop_fld_2308 := by
      rw [if_pos core_arithmetic_eq_lem_8044, if_pos (convex_measure_eq_lem_5268 1), if_pos (convex_measure_eq_lem_5268 0),
          zmod_iff_lem_2,
        matrix_linear_eq_lem_8736, matrix_linear_eq_lem_8736]
      exact Q'.convex_measure_eq_of_lin_indep_zmod_lem_2 }
  exact ⟨m.convexMeasureDef_638, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end ConvexMeasureNs34
namespace ConvexMeasureNs552.CoreArithmeticNs3616
open ConvexMeasureNs34
variable {d : ConvexMeasureNs552 a b} {X Y Z : ConvexMeasureNs34 a} {X' Y' Z' : ConvexMeasureNs34 b}
theorem polynomial_rings_prop_lem_2038 (h : d.CoreArithmeticNs3616 X X') : d.WittSubspacePointsNs4 X := by
  unfold ConvexMeasureNs552.WittSubspacePointsNs4; rw [← h.1, ← h.2]; exact X'.matrix_linear_eq_lem_3368
theorem F (h : d.CoreArithmeticNs3616 X X') {v} (core_arithmetic_eq_lem_15176 : v ≠ 0) : X'.F v = d.convexMeasureDef_370 (X.F v) :=
  (show Eqv X' (X.map d h.polynomial_rings_prop_lem_2038) from h).F core_arithmetic_eq_lem_15176
theorem H (h : d.CoreArithmeticNs3616 X X') {φ} (hφ : MatrixLinearNs2146 p φ) : X'.H φ = d.convexMeasureDef_370 (X.H φ) :=
  (show Eqv X' (X.map d h.polynomial_rings_prop_lem_2038) from h).H hφ
theorem convex_measure_eq_lem_6218 (h : d.CoreArithmeticNs3616 X X') (s) : X'.convex_measure_eq_lem_6218 s = d.convexMeasureDef_370 (X.convex_measure_eq_lem_6218 s) := by
  have z : ∀ {N : ConvexMeasureNs826.{0} K} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (W : ConvexMeasureNs34 b),
      tensorLiouvilleDef_126 (W.F (absZmodDef_34 s)) (W.H (absZmodDef_42 s)) = 0 :=
    fun W => by rw [W.matrix_linear_eq_lem_12230.integral_eq_lem_466 (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_ne_zero_of_zmod_lem_20 s),
        if_pos (matrix_linear_iff_of_zmod_lem_2.2 rfl)]
  have e : tensorLiouvilleDef_126 (d.convexMeasureDef_370 (X.F (absZmodDef_34 s))) (d.convexMeasureDef_370 (X.H (absZmodDef_42 s))) ≤ tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) (X.H (absZmodDef_42
      s)) := by
    rw [← h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), ← h.H (matrix_linear_eq_of_zmod_lem_28 s), z, z]
  unfold ConvexMeasureNs34.convex_measure_eq_lem_6218
  rw [h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 e)).symm.trans (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 _
      _).symm
theorem trans {d' : ConvexMeasureNs552 b c} {X'' : ConvexMeasureNs34 c} (h : d.CoreArithmeticNs3616 X X') (h' : d'.CoreArithmeticNs3616 X' X'') :
    (d.trans d').CoreArithmeticNs3616 X X'' :=
  ⟨by rw [ConvexMeasureNs552.convex_measure_eq_lem_5526, ← h.1, ← h'.1], by rw [ConvexMeasureNs552.convex_measure_eq_lem_5526, ← h.2, ← h'.2]⟩
theorem congr (h : d.CoreArithmeticNs3616 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.CoreArithmeticNs3616 Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem convex_measure_eq_lem_100 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Y Y') (hc : ConvexMeasureNs92 X Y) :
    ConvexMeasureNs92 X' Y' ∧ convex_measure_eq_lem_828 X' Y' = convex_measure_eq_lem_828 X Y := by
  have k := fun {z} (hz : Y.IsMatrixLinearEqPred1266 0 z) => convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h'.polynomial_rings_prop_lem_2038 hz
  have f₁ : X'.f 1 = d.convexMeasureDef_370 (X.f 1) := h.F (matrix_linear_ne_zero_lem 1)
  have h₁ : X'.h 1 = d.convexMeasureDef_370 (X.h 1) := h.H (convex_measure_eq_lem_5268 1)
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, convex_measure_eq_lem_828, convex_measure_eq_lem_828, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.CoreArithmeticNs3616 X X') (t : ℝ≥0) : d.CoreArithmeticNs3616 (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.convexMeasureDef_370 (t • X.f 0); rw [h.1]; exact (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 t _).symm,
    by show t • X'.h 0 = d.convexMeasureDef_370 (t • X.h 0); rw [h.2]; exact (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 t _).symm⟩
theorem core_arithmetic_prop_lem_8 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Y Y') (hs : ConvexMeasureNs1172 X Y Z) (hs' : ConvexMeasureNs1172 X' Y' Z') :
    d.CoreArithmeticNs3616 Z Z' := by
  have k := fun {z} (hz : Y.IsMatrixLinearEqPred1266 0 z) => convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h'.polynomial_rings_prop_lem_2038 hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (convex_measure_eq_lem_5672 d.toConvexMeasureNs2184 (k hs.1.2.1).2.2.le).symm⟩
theorem convex_measure_eq_lem_10 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Z Z') (hs : ConvexMeasureNs1172 X Y Z) (hs' : ConvexMeasureNs1172 X' Y' Z') :
    d.CoreArithmeticNs3616 Y Y' := by
  have kf : X.IsMatrixLinearEqPred1266 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 hs.1.symm.1
  have val_fld_1420 : X.IsMatrixLinearEqPred1266 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652 hs.1.symm.2.1
  exact ⟨by rw [hs'.convex_measure_eq_lem_10.1, hs.convex_measure_eq_lem_10.1, h.2, h'.1,
      core_arithmetic_eq_lem_23264 d h.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) kf],
    by rw [hs'.convex_measure_eq_lem_10.2, hs.convex_measure_eq_lem_10.2, h.1, h'.2,
        core_arithmetic_eq_lem_21252 d h.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) val_fld_1420]⟩
theorem det_sum_exists_lem (h : d.CoreArithmeticNs3616 X X') : (d.tensor_liouville_le_lem_2 (tau_2 p)).CoreArithmeticNs3616 X.det_sum_exists_lem X'.det_sum_exists_lem := by
  unfold ConvexMeasureNs552.CoreArithmeticNs3616
  rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280, convex_measure_eq_lem_6280, ConvexMeasureNs552.convex_measure_eq_lem_948, ConvexMeasureNs552.convex_measure_eq_lem_948]
  exact ⟨h.2, h.1⟩
theorem tensor_liouville_le_lem_2 (h : d.CoreArithmeticNs3616 X X') (ι) : (d.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p ι)).CoreArithmeticNs3616 (X.tensor_liouville_le_lem_2 ι) (X'.tensor_liouville_le_lem_2 ι) :=
  ⟨by rw [convex_measure_eq_lem_6442, convex_measure_eq_lem_6442, ConvexMeasureNs552.convex_measure_eq_lem_948]; exact h.F (matrix_linear_ne_zero_lem _),
    by rw [convex_measure_eq_lem_1110, convex_measure_eq_lem_1110, ConvexMeasureNs552.convex_measure_eq_lem_948]; exact h.H (convex_measure_eq_lem_5268 _)⟩
end ConvexMeasureNs552.CoreArithmeticNs3616
def MatrixLinearNs2836.ConvexMeasureNs1696 (Q : MatrixLinearNs2836 a) (G : ConvexMeasureNs34 a) : Prop
    := G.IsMatrixLinearEqPred1266 0 (Q.F (e p 0)) ∧ G.IsMatrixLinearEqPred1266 0 (Q.F (e p 1))
def MatrixLinearNs2836.CoreArithmeticNs2236 (Q : MatrixLinearNs2836 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.convexMeasureDef_370 (primeDef_232 p 0 n) ξ = ξ) → tensorLiouvilleDef_126 (Q.F (e p 0)) ξ ≤ 0
theorem ConvexMeasureNs34.convex_measure_prop_lem_1810 {X G : ConvexMeasureNs34 a} {Q : MatrixLinearNs2836 a} {Q' : MatrixLinearNs2836 (a.comp (tau_2 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.ConvexMeasureNs1696 G) (hQ' : Q'.ConvexMeasureNs1696 G.det_sum_exists_lem) :
    X.ConvexMeasureNs92 G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end PlacedTensorLiouville.MatrixLinearNs370
