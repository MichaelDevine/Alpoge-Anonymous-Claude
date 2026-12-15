module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs34
import Proofs.CoreArithmetic.CoreArithmeticNs3196TwoCoreArithmeticEq
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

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
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem convex_measure_eq_lem_5848 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : ConvexMeasureNs1212 a (fun d => t • X.F d) fun φ => t • X.H φ where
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
theorem convex_measure_eq_lem_6476 (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs1212 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  prop_fld_178 g d hd := by rw [core_arithmetic_eq_lem_24402, X.prop_fld_178 g d hd, Y.prop_fld_178 g d hd]
  prop_fld_2368 g φ hφ := by rw [core_arithmetic_eq_lem_24402, X.prop_fld_2368 g φ hφ, Y.prop_fld_2368 g φ hφ]
  convex_measure_eq_lem_2454 c d hc := by rw [X.convex_measure_eq_lem_2454 c d hc, Y.convex_measure_eq_lem_2454 c d hc]
  convex_measure_ne_zero_lem_106 c φ hc := by rw [X.convex_measure_ne_zero_lem_106 c φ hc, Y.convex_measure_ne_zero_lem_106 c φ hc]
  mean := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, X.mean, Y.mean, add_zero]
  matrix_linear_eq_lem_3368 := Y.matrix_linear_eq_lem_3368.box X.matrix_linear_eq_lem_3368 h.1 h.2.1
  prop_fld_870 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 (abs_lt_lem_34 X.matrix_linear_eq_lem_12230 0 1) (abs_lt_lem_34 h.symm 0 1) (abs_lt_lem_34 h 0 1)
    (abs_lt_lem_34 Y.matrix_linear_eq_lem_12230 0 1) X.prop_fld_870 (core_arithmetic_eq_zero_lem_212 h zero_ne_one) (core_arithmetic_eq_zero_lem_212 h.symm zero_ne_one) Y.prop_fld_870
  prop_fld_1788 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368 Y.matrix_linear_eq_lem_3368 h.1 (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1) (abs_eq_zero_lem_130 h.symm 0 1) (abs_eq_zero_lem_130 h 0 1)
    (abs_eq_zero_lem_130 Y.matrix_linear_eq_lem_12230 0 1) X.prop_fld_1788 (core_arithmetic_eq_zero_lem_464 h zero_ne_one) (core_arithmetic_eq_zero_lem_464 h.symm zero_ne_one) Y.prop_fld_1788
  prop_fld_784 := core_arithmetic_eq_zero_lem_198 X.matrix_linear_eq_lem_3368.symm Y.matrix_linear_eq_lem_3368.symm h.2.1.symm (abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1).symm
    (abs_eq_zero_lem_130 h.symm 0 1).symm (abs_eq_zero_lem_130 h 0 1).symm (abs_eq_zero_lem_130 Y.matrix_linear_eq_lem_12230 0 1).symm X.prop_fld_784
    (core_arithmetic_eq_zero_lem_766 h zero_ne_one) (core_arithmetic_eq_zero_lem_766 h.symm zero_ne_one) Y.prop_fld_784
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by
    rw [core_arithmetic_eq_lem_2620 h (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem 1) (by simp),
      core_arithmetic_eq_lem_2620 h (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem 1) (by simp), X.convex_measure_eq_of_lin_indep_zmod_lem_2, Y.convex_measure_eq_of_lin_indep_zmod_lem_2]
  prop_fld_2308 := by
    rw [core_arithmetic_eq_lem_8586 h (u := e p 0) core_arithmetic_eq_lem_8044 (by simp) (convex_measure_eq_lem_5268 1) (by simp),
      core_arithmetic_eq_lem_8586 h (u := e p 0) (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 1) (by simp), X.prop_fld_2308, Y.prop_fld_2308]
def box (X Y : ConvexMeasureNs34 a) (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs34 a := (convex_measure_eq_lem_6476 h).convexMeasureDef_638
@[simp] theorem convex_measure_eq_lem_2142 (h : ConvexMeasureNs92 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem convex_measure_eq_lem_4072 (h : ConvexMeasureNs92 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def ConvexMeasureNs1172 (X Y Z : ConvexMeasureNs34 a) : Prop := ConvexMeasureNs92 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : ConvexMeasureNs34 a) : Prop := ∃ Y, ConvexMeasureNs1172 X Y Z
theorem convex_measure_eq_lem_3594 (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs1172 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem convex_measure_eq_lem_6456 (X : ConvexMeasureNs34 a) :
    ConvexMeasureNs1212 (a.comp (tau_2 p)) (fun d => X.H (zmodDef_334 d))
      fun φ => open Classical in if MatrixLinearNs2146 p φ then X.F (matrixLinearDef_976 φ) else 0 where
  prop_fld_178 g d hd := by rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_2368 _ _ (matrix_linear_ne_zero_lem_766 hd), ← matrix_linear_eq_lem_4044]
  prop_fld_2368 g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.IsAbsZmodEqPred2 g), ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ (matrix_linear_ne_zero_lem_390 hφ), matrix_linear_eq_lem_8864 g hφ]
  convex_measure_eq_lem_2454 c d hc := by rw [matrix_linear_eq_of_zmod_lem_158, X.convex_measure_ne_zero_lem_106 c _ hc]
  convex_measure_ne_zero_lem_106 c φ hc := by
    by_cases hφ : MatrixLinearNs2146 p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), zmod_eq_lem_392 hc hφ, X.convex_measure_eq_lem_2454 c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (zmod_iff_lem_20 hc).1 hφ)]
  mean := by rw [zmod_eq_lem_1004, X.matrix_linear_eq_zero_lem_978 (convex_measure_eq_lem_5268 0)]
  matrix_linear_eq_lem_3368 := by simpa only [zmod_eq_lem_1004, ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using X.matrix_linear_eq_lem_3368.symm
  prop_fld_870 := by simpa only [zmod_eq_lem_1004] using X.prop_fld_784
  prop_fld_1788 := by
    simpa only [zmod_eq_lem_1004, ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using core_arithmetic_eq_zero_lem_578 X.matrix_linear_eq_lem_12230 zero_ne_one
  prop_fld_784 := by simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using X.prop_fld_870
  convex_measure_eq_of_lin_indep_zmod_lem_2 := by simpa only [core_arithmetic_eq_lem_16370, zmod_eq_lem_1004] using X.prop_fld_2308
  prop_fld_2308 := by
    simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), ite_eq_left core_arithmetic_eq_lem_8044, matrix_linear_eq_lem_8736, zmod_iff_lem_2] using X.convex_measure_eq_of_lin_indep_zmod_lem_2
def det_sum_exists_lem (X : ConvexMeasureNs34 a) : ConvexMeasureNs34 (a.comp (tau_2 p)) := (convex_measure_eq_lem_6456 X).convexMeasureDef_638
theorem convex_measure_eq_lem_6536 (X : ConvexMeasureNs34 a) (d) : X.det_sum_exists_lem.F d = X.H (zmodDef_334 d) := rfl
theorem convex_measure_eq_lem_5948 (X : ConvexMeasureNs34 a) {φ} (h : MatrixLinearNs2146 p φ) : X.det_sum_exists_lem.H φ = X.F (matrixLinearDef_976 φ) := ite_eq_left h
@[simp] theorem convex_measure_eq_lem_1302 (X : ConvexMeasureNs34 a) (i) : X.det_sum_exists_lem.f i = X.h i := by
  rw [f, convex_measure_eq_lem_6536 X, zmod_eq_lem_1004]
@[simp] theorem convex_measure_eq_lem_6280 (X : ConvexMeasureNs34 a) (i) : X.det_sum_exists_lem.h i = X.f i := by
  rw [h, convex_measure_eq_lem_5948 X (convex_measure_eq_lem_5268 i), matrix_linear_eq_lem_8736]
theorem convex_measure_eq_lem_5832 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) :
    ConvexMeasureNs1212 (a.comp (polynomial_rings_eq_lem_944 p ι)) (fun d => X.F (zmodDef_72 ι d)) fun φ => X.H (matrixLinearDef_1534 ι φ) := by
  obtain ⟨g, core_arithmetic_eq_lem_15176, hφ⟩ := core_arithmetic_mem_lem_204 (p := p) ι
  have f₀ : X.F (zmodDef_72 ι (e p 0)) = a.convexMeasureDef_370 g (X.f 0) := by rw [X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 0), core_arithmetic_eq_lem_15176 _ (by simp)]
  have f₁ : X.F (zmodDef_72 ι (e p 1)) = a.convexMeasureDef_370 g (X.f 1) := by rw [X.prop_fld_178 g _ (matrix_linear_ne_zero_lem 1), core_arithmetic_eq_lem_15176 _ (by simp)]
  have f₂ : X.F (zmodDef_72 ι (e p 0 + e p 1)) = a.convexMeasureDef_370 g (X.F (e p 0 + e p 1)) := by
    rw [X.prop_fld_178 g _ core_arithmetic_ne_zero_lem_300, core_arithmetic_eq_lem_15176 _ (by simp)]
  have h₀ : X.H (matrixLinearDef_1534 ι (IsZmodEventuallyPred p 0)) = a.convexMeasureDef_370 g (X.h 0) := by rw [X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 0), ← hφ _ (by simp)]
  have h₁ : X.H (matrixLinearDef_1534 ι (IsZmodEventuallyPred p 1)) = a.convexMeasureDef_370 g (X.h 1) := by rw [X.prop_fld_2368 g _ (convex_measure_eq_lem_5268 1), ← hφ _ (by simp)]
  have h₂ : X.H (matrixLinearDef_1534 ι (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1)) = a.convexMeasureDef_370 g (X.H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1)) := by
    rw [X.prop_fld_2368 g _ core_arithmetic_eq_lem_8044, ← hφ _ (by simp)]
  exact {
    prop_fld_178 g d hd := by
      rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ ((map_ne_zero_iff _ (inj_eq_lem_320 ι)).2 hd), matrix_linear_eq_lem_5276]
    prop_fld_2368 g φ hφ := by rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_2368 _ _ (hφ.matrixLinearDef_1534 ι), ← matrix_linear_mem_lem_342]
    convex_measure_eq_lem_2454 c d hc := by rw [LinearMap.map_smul, X.convex_measure_eq_lem_2454 c _ hc]
    convex_measure_ne_zero_lem_106 c φ hc := by rw [core_arithmetic_exists_of_zmod_lem_6, X.convex_measure_ne_zero_lem_106 c _ hc]
    mean := by rw [matrix_linear_eq_lem_4856, X.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_lem _)]
    matrix_linear_eq_lem_3368 := by rw [f₀, h₀]; exact (convex_measure_eq_lem_2072 _ _).2 X.matrix_linear_eq_lem_3368
    prop_fld_870 := by rw [f₀, f₁]; exact (convex_measure_eq_lem_2520 _ _ _ _).trans X.prop_fld_870
    prop_fld_1788 := by rw [f₀, h₁]; exact (convex_measure_eq_lem_2520 _ _ _ _).trans X.prop_fld_1788
    prop_fld_784 := by rw [h₀, h₁]; exact (convex_measure_eq_lem_2520 _ _ _ _).trans X.prop_fld_784
    convex_measure_eq_of_lin_indep_zmod_lem_2 := by rw [f₀, f₁, f₂, ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.convex_measure_eq_of_lin_indep_zmod_lem_2]
    prop_fld_2308 := by rw [h₀, h₁, h₂, ← core_arithmetic_eq_lem_24402, ← core_arithmetic_eq_lem_24402, X.prop_fld_2308] }
def tensor_liouville_le_lem_2 (X : ConvexMeasureNs34 a) (ι : ℕ ↪ ℕ) : ConvexMeasureNs34 (a.comp (polynomial_rings_eq_lem_944 p ι)) := (convex_measure_eq_lem_5832 X ι).convexMeasureDef_638
@[simp] theorem convex_measure_eq_lem_6442 (X : ConvexMeasureNs34 a) (ι i) : (X.tensor_liouville_le_lem_2 ι).f i = X.f (ι i) := congrArg X.F (matrix_linear_eq_lem_4856 ι i)
@[simp] theorem convex_measure_eq_lem_1110 (X : ConvexMeasureNs34 a) (ι i) : (X.tensor_liouville_le_lem_2 ι).h i = X.h (ι i) := congrArg X.H (matrix_linear_eq_lem_5900 ι i)
theorem convex_measure_eq_lem_5982 (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) :
    ConvexMeasureNs1212 b (fun v => d.convexMeasureDef_370 (X.F v)) fun φ => d.convexMeasureDef_370 (X.H φ) := by
  have kf := abs_lt_lem_34 X.matrix_linear_eq_lem_12230 0 1
  have val_fld_1420 := abs_eq_zero_lem_130 X.matrix_linear_eq_lem_12230 0 1
  have s₀ := convex_measure_eq_lem_5268 (p := p) 0
  have s₁ := convex_measure_eq_lem_5268 (p := p) 1
  have s₂ := core_arithmetic_eq_lem_8044 (p := p)
  exact {
    prop_fld_178 g v core_arithmetic_eq_lem_15176 := by rw [← d.convex_measure_eq_lem_6662, X.prop_fld_178 g v core_arithmetic_eq_lem_15176]
    prop_fld_2368 g φ hφ := by rw [← d.convex_measure_eq_lem_6662, X.prop_fld_2368 g φ hφ]
    convex_measure_eq_lem_2454 c v hc := by rw [X.convex_measure_eq_lem_2454 c v hc]
    convex_measure_ne_zero_lem_106 c φ hc := by rw [X.convex_measure_ne_zero_lem_106 c φ hc]
    mean := (convex_measure_eq_lem_2596 _ _).trans X.mean
    matrix_linear_eq_lem_3368 := h
    prop_fld_870 := (convex_measure_eq_lem_500 _ _).trans ((convex_measure_eq_lem_402 _ h kf).2.1.trans ((convex_measure_eq_lem_500 _ _).trans X.prop_fld_870))
    prop_fld_1788 := (convex_measure_eq_lem_500 _ _).trans ((convex_measure_eq_lem_402 _ h val_fld_1420).2.1.trans ((convex_measure_eq_lem_500 _ _).trans X.prop_fld_1788))
    prop_fld_784 := (convex_measure_eq_lem_500 _ _).trans ((convex_measure_eq_lem_402 _ h val_fld_1420).2.2.trans ((convex_measure_eq_lem_500 _ _).trans X.prop_fld_784))
    convex_measure_eq_of_lin_indep_zmod_lem_2 := by
      have k : FilteredRingGrading.WittSubspacePointsNs4 (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_18 s₀ (by simp) (matrix_linear_ne_zero_lem 1) (.inl (by simp))
      rw [convex_measure_eq_lem_5090, ← core_arithmetic_eq_lem_21252 d h s₀ (by simp) k, convex_measure_eq_lem_5090, X.convex_measure_eq_of_lin_indep_zmod_lem_2, convex_measure_eq_lem_5090,
        core_arithmetic_eq_lem_21252 d h s₀ (by simp) kf, convex_measure_eq_lem_5090]
    prop_fld_2308 := by
      have k : FilteredRingGrading.WittSubspacePointsNs4 (X.f 0) (X.H (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1)) (X.h 1) :=
        X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_30 s₂ (by simp) s₁ (.inl (by simp))
      rw [convex_measure_eq_lem_5090, ← core_arithmetic_eq_lem_23264 d h s₂ (by simp) k, convex_measure_eq_lem_5090, X.prop_fld_2308, convex_measure_eq_lem_5090,
        core_arithmetic_eq_lem_23264 d h s₀ (by simp) val_fld_1420, convex_measure_eq_lem_5090] }
def map (X : ConvexMeasureNs34 a) (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) : ConvexMeasureNs34 b := (convex_measure_eq_lem_5982 d h).convexMeasureDef_638
theorem convex_measure_eq_lem_1840 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : i.core_arithmetic_le_of_poly_lem_2.WittSubspacePointsNs4 X := (convex_measure_eq_lem_2072 _ _).2 X.matrix_linear_eq_lem_3368
def convexMeasureDef_358 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) : ConvexMeasureNs34 b := X.map i.core_arithmetic_le_of_poly_lem_2 (convex_measure_eq_lem_1840 i X)
@[simp] theorem convex_measure_eq_lem_7578 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) (v) : (X.convexMeasureDef_358 i).F v = i.convexMeasureDef_370 (X.F v) := rfl
@[simp] theorem convex_measure_eq_lem_6004 (X : ConvexMeasureNs34 a) (i : ConvexMeasureNs142 a b) (φ) : (X.convexMeasureDef_358 i).H φ = i.convexMeasureDef_370 (X.H φ) := rfl
theorem convex_measure_eq_lem_5780 (d : ConvexMeasureNs552 a b) (h : d.WittSubspacePointsNs4 X) : d.CoreArithmeticNs3616 X (X.map d h) := ⟨rfl, rfl⟩
theorem convex_measure_eq_lem_382 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : i.core_arithmetic_le_of_poly_lem_2.CoreArithmeticNs3616 X (X.convexMeasureDef_358 i) := ⟨rfl, rfl⟩
theorem convex_measure_eq_lem_7336 (i : ConvexMeasureNs142 a b) (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).convexMeasureDef_358 i = t • X.convexMeasureDef_358 i :=
  convex_measure_eq_lem_5192 (fun _ => convex_measure_eq_zero_lem_1064 i.hom (i.matrixLinearDef_900 Unit) t _) fun _ => convex_measure_eq_zero_lem_1064 i.hom (i.matrixLinearDef_900 Unit) t _
theorem convex_measure_eq_lem_4028 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) : X.det_sum_exists_lem.convexMeasureDef_358 (i.tensor_liouville_le_lem_2 (tau_2 p)) = (X.convexMeasureDef_358 i).det_sum_exists_lem :=
  convex_measure_eq_lem_5192 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.convexMeasureDef_370 (MatrixLinearNs2146 p φ) _ _).trans (if_congr Iff.rfl rfl (convex_measure_eq_zero_lem_734 i.hom (i.matrixLinearDef_900 Unit)))
theorem convex_measure_eq_lem_4168 (t : ℝ≥0) (X : ConvexMeasureNs34 a) : (t • X).det_sum_exists_lem = t • X.det_sum_exists_lem :=
  convex_measure_eq_lem_5192 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (MatrixLinearNs2146 p φ) _ _).trans (if_congr Iff.rfl rfl (CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 t))).symm
theorem convex_measure_eq_lem_480 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (ι) : (t • X).tensor_liouville_le_lem_2 ι = t • X.tensor_liouville_le_lem_2 ι := rfl

theorem ConvexMeasureNs92.smul (h : ConvexMeasureNs92 X Y) (s t : ℝ≥0) : ConvexMeasureNs92 (s • X) (t • Y) :=
  have k : ∀ {z}, Y.IsMatrixLinearEqPred1266 0 z → (t • Y).IsMatrixLinearEqPred1266 0 (s • z) := fun hz => Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_2440 (Y.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem ConvexMeasureNs1172.sum_eq_lem_4 (h : ConvexMeasureNs1172 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem ConvexMeasureNs1172.mvpoly_poly_coeff_eventually_lem (h : ConvexMeasureNs1172 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.sum_eq_lem_4.F (matrix_linear_ne_zero_lem i)
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_26 (h : ConvexMeasureNs1172 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.sum_eq_lem_4.H (convex_measure_eq_lem_5268 i)
private theorem ConvexMeasureNs1172.convex_measure_eq_lem_1940 (h : ConvexMeasureNs1172 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.mvpoly_poly_coeff_eventually_lem, h.convex_measure_eq_lem_26, convex_measure_eq_lem_5090 (X.f i), convex_measure_eq_lem_5090 (X.h i), (core_arithmetic_eq_lem_16966 X i).convex_measure_eq_lem_4070 (abs_lt_lem_34 h.1.symm i i),
    (core_arithmetic_eq_lem_16966 X i).symm.convex_measure_eq_lem_4070 (abs_eq_zero_lem_130 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem ConvexMeasureNs1172.convex_measure_eq_lem_100 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) : ConvexMeasureNs92 Z W := by
  rw [ConvexMeasureNs92, h.mvpoly_poly_coeff_eventually_lem, h.convex_measure_eq_lem_26, h.mvpoly_poly_coeff_eventually_lem, h.convex_measure_eq_lem_26]
  exact ⟨W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.1 hY.1, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.1 hY.2.1, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.2.1 hY.2.2.1,
    W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 hX.2.2.2 hY.2.2.2⟩
theorem ConvexMeasureNs1172.convex_measure_eq_lem_5748 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (IsConvexMeasureExistsPred82 : ConvexMeasureNs92 Z W) : ConvexMeasureNs92 Y W := by
  rw [ConvexMeasureNs92, (h.convex_measure_eq_lem_1940 0).1, (h.convex_measure_eq_lem_1940 0).2, (h.convex_measure_eq_lem_1940 1).1, (h.convex_measure_eq_lem_1940 1).2]
  exact ⟨W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.1 hX.2.1, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.1 hX.1, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.2.1 hX.2.2.2,
    W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 IsConvexMeasureExistsPred82.2.2.2 hX.2.2.1⟩
theorem ConvexMeasureNs1172.symm (h : ConvexMeasureNs1172 X Y Z) : ConvexMeasureNs1172 Y X Z :=
  ⟨h.1.symm, h.2.1.trans (convex_measure_eq_lem_5090 _ _), h.2.2.trans (convex_measure_eq_lem_5090 _ _)⟩
theorem ConvexMeasureNs1172.F (h : ConvexMeasureNs1172 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.sum_eq_lem_4.F hd
theorem ConvexMeasureNs1172.H (h : ConvexMeasureNs1172 X Y Z) {φ} (hφ : MatrixLinearNs2146 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.sum_eq_lem_4.H hφ
theorem ConvexMeasureNs1172.convex_measure_eq_lem_6218 (h : ConvexMeasureNs1172 X Y Z) (s) : Z.convex_measure_eq_lem_6218 s = X.convex_measure_eq_lem_6218 s ⊞₂ Y.convex_measure_eq_lem_6218 s := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_6218, h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s),
    core_arithmetic_eq_lem_13936 h.1 (matrix_linear_ne_zero_of_zmod_lem_20 s) (matrix_linear_eq_of_zmod_lem_28 s) (matrix_linear_iff_of_zmod_lem_2.2 rfl), convex_measure_eq_lem_5054]
  rfl
theorem ConvexMeasureNs1172.convex_measure_eq_lem_828 {W} (h : ConvexMeasureNs1172 X Y Z) (hX : ConvexMeasureNs92 X W) (hY : ConvexMeasureNs92 Y W) :
    convex_measure_eq_lem_828 Z W = convex_measure_eq_lem_828 X W + convex_measure_eq_lem_828 Y W := by
  rw [ConvexMeasureNs34.convex_measure_eq_lem_828, h.2.1, convex_measure_eq_lem_500, W.matrix_linear_eq_lem_3368.convex_measure_eq_lem_5946 hX.1 hY.1, convex_measure_eq_lem_500 (W.f 0), convex_measure_eq_lem_500 (W.f 0)]
theorem ConvexMeasureNs1172.convex_measure_eq_lem_10 (h : ConvexMeasureNs1172 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.convex_measure_eq_lem_1940 0
theorem ConvexMeasureNs1172.smul (h : ConvexMeasureNs1172 X Y Z) (t : ℝ≥0) : ConvexMeasureNs1172 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (convex_measure_eq_lem_5054 _ _ _), (congrArg (t • ·) h.2.2).trans (convex_measure_eq_lem_5054 _ _ _)⟩
theorem convex_measure_eq_lem_674 (X : ConvexMeasureNs34 a) (s t : ℝ≥0) : ConvexMeasureNs1172 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.matrix_linear_eq_lem_12230.smul s t, (convex_measure_mem_lem_142 _ _ _).symm, (convex_measure_mem_lem_142 _ _ _).symm⟩
theorem convex_measure_eq_lem_6080 (t : ℝ≥0) (X : ConvexMeasureNs34 a) (s) : (t • X).convex_measure_eq_lem_6218 s = t • X.convex_measure_eq_lem_6218 s := by
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, convex_measure_eq_lem_4114, convex_measure_eq_lem_880, ← convex_measure_eq_lem_5054, ← mul_smul, ← mul_smul, mul_comm]
theorem convex_measure_eq_lem_70 (s t : ℝ≥0) (X : ConvexMeasureNs34 a) : s • t • X = (s * t) • X :=
  convex_measure_eq_lem_5192 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem convex_measure_eq_lem_98 (X : ConvexMeasureNs34 a) : (1 : ℝ≥0) • X = X :=
  convex_measure_eq_lem_5192 (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.convex_measure_eq_lem_100 (h : Le X Y) : ConvexMeasureNs92 X Y :=
  have ⟨_, hs⟩ := h
  (hs.convex_measure_eq_lem_100 X.matrix_linear_eq_lem_12230 hs.1.symm).symm
theorem Le.core_arithmetic_eq_lem_114 (X : ConvexMeasureNs34 a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, convex_measure_eq_lem_98] using convex_measure_eq_lem_674 X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : ConvexMeasureNs92 X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : ConvexMeasureNs92 X E := (hE.convex_measure_eq_lem_5748 (Le.convex_measure_eq_lem_100 ⟨D, hD⟩).symm hc.symm).symm
  have hDE : ConvexMeasureNs92 D E := hD.convex_measure_eq_lem_5748 hXE hE.1
  refine ⟨D.box E hDE, ((convex_measure_eq_lem_3594 hDE).convex_measure_eq_lem_100 hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1594 hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_1594 hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem convex_measure_eq_lem_1682 (X : ConvexMeasureNs34 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using convex_measure_eq_lem_674 X s (t - s)⟩
theorem ConvexMeasureNs92.det_sum_exists_lem (h : ConvexMeasureNs92 X Y) : ConvexMeasureNs92 X.det_sum_exists_lem Y.det_sum_exists_lem := by
  simp only [ConvexMeasureNs92, IsMatrixLinearEqPred1266, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem ConvexMeasureNs92.tensor_liouville_le_lem_2 (h : ConvexMeasureNs92 X Y) (ι) : ConvexMeasureNs92 (X.tensor_liouville_le_lem_2 ι) (Y.tensor_liouville_le_lem_2 ι) := by
  simp only [ConvexMeasureNs92, IsMatrixLinearEqPred1266, convex_measure_eq_lem_6442, convex_measure_eq_lem_1110]
  exact ⟨abs_lt_lem_34 h _ _, abs_eq_zero_lem_130 h _ _, abs_lt_lem_34 h _ _, abs_eq_zero_lem_130 h _ _⟩
theorem Le.det_sum_exists_lem (h : Le X Y) : Le X.det_sum_exists_lem Y.det_sum_exists_lem :=
  h.elim fun D hD => ⟨D.det_sum_exists_lem, hD.1.det_sum_exists_lem, by simpa only [convex_measure_eq_lem_1302] using hD.2.2, by simpa only [convex_measure_eq_lem_6280] using hD.2.1⟩
private theorem convex_measure_iff_lem_360 (i : ConvexMeasureNs142 a b) : ConvexMeasureNs92 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) ↔ ConvexMeasureNs92 X Y :=
  have k : ∀ {z}, (Y.convexMeasureDef_358 i).IsMatrixLinearEqPred1266 0 (i.convexMeasureDef_370 z) ↔ Y.IsMatrixLinearEqPred1266 0 z := convex_measure_prop_lem_716 i.hom (i.matrixLinearDef_900 Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.convexMeasureDef_358 (h : Le X Y) (i : ConvexMeasureNs142 a b) : Le (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) :=
  h.elim fun D hD => ⟨D.convexMeasureDef_358 i, (convex_measure_iff_lem_360 i).2 hD.1,
    (congrArg i.convexMeasureDef_370 hD.2.1).trans (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _),
    (congrArg i.convexMeasureDef_370 hD.2.2).trans (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _)⟩
theorem convex_measure_iff_lem_234 (i : ConvexMeasureNs142 a b) : ConvexMeasureNs92 (X.convexMeasureDef_358 i) (Y.convexMeasureDef_358 i) ↔ ConvexMeasureNs92 X Y := convex_measure_iff_lem_360 i
theorem matrix_zmod_exists_lem_12 (i : ConvexMeasureNs142 a b) (X : ConvexMeasureNs34 a) (s) : (X.convexMeasureDef_358 i).convex_measure_eq_lem_6218 s = i.convexMeasureDef_370 (X.convex_measure_eq_lem_6218 s) :=
  ((convex_measure_eq_zero_lem_1064 i.hom (i.matrixLinearDef_900 Unit) _ _).trans (congrArg _ (convex_measure_eq_lem_1150 i.hom (i.matrixLinearDef_900 Unit) _ _))).symm
theorem matrix_zmod_exists_lem_16 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (X : ConvexMeasureNs34 a) s, X.det_sum_exists_lem.convex_measure_eq_lem_6218 s = X.convex_measure_eq_lem_6218 (γ • s) := by
  refine ⟨CoreArithmeticNs3196.matrix_lt_lem p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, mvpoly_poly_eq_lem_1066⟩, c', hc', ec'⟩ := zmod_ne_zero_lem_90 s
  rw [convex_measure_eq_lem_6218, convex_measure_eq_lem_6218, convex_measure_eq_lem_6536, convex_measure_eq_lem_5948 X (matrix_linear_eq_of_zmod_lem_28 s), mvpoly_poly_eq_lem_1066, ec', matrix_linear_ne_zero_lem_380 (smul_ne_zero hc' (matrix_linear_ne_zero_of_zmod_lem_20 _)),
    X.convex_measure_eq_lem_2454 c' _ hc', X.convex_measure_ne_zero_lem_106 c _ hc, convex_measure_eq_lem_5090]
private theorem convex_measure_eq_of_tendsto_lem_16 (X : ℕ → ConvexMeasureNs34 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    ConvexMeasureNs1212 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have artinGaloisDef_74 : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun core_arithmetic_eq_lem_15176 => tendsto_nhds_limUnder ((core_arithmetic_eq_of_tendsto_lem_10 hx core_arithmetic_eq_lem_15176).imp fun _ h => h.1)
  have coreArithmeticDef_228 : ∀ {φ}, MatrixLinearNs2146 p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((core_arithmetic_eq_of_tendsto_lem_14 hx' hφ).imp fun _ h => h.1)
  have f₀ := artinGaloisDef_74 (matrix_linear_ne_zero_lem 0)
  have f₁ := artinGaloisDef_74 (matrix_linear_ne_zero_lem 1)
  have h₀ := coreArithmeticDef_228 (convex_measure_eq_lem_5268 0)
  have h₁ := coreArithmeticDef_228 (convex_measure_eq_lem_5268 1)
  exact {
    prop_fld_178 g v core_arithmetic_eq_lem_15176 := by
      have := ((cont_exists_lem_12 a g).tendsto _).comp (artinGaloisDef_74 core_arithmetic_eq_lem_15176)
      simp only [Function.comp_def, ConvexMeasureNs34.prop_fld_178 _ g v core_arithmetic_eq_lem_15176] at this
      exact this.limUnder_eq.symm
    prop_fld_2368 g φ hφ := by
      have := ((cont_exists_lem_12 a g).tendsto _).comp (coreArithmeticDef_228 hφ)
      simp only [Function.comp_def, ConvexMeasureNs34.prop_fld_2368 _ g φ hφ] at this
      exact this.limUnder_eq.symm
    convex_measure_eq_lem_2454 c v hc := by simp only [ConvexMeasureNs34.convex_measure_eq_lem_2454 _ c v hc]
    convex_measure_ne_zero_lem_106 c φ hc := by simp only [ConvexMeasureNs34.convex_measure_ne_zero_lem_106 _ c φ hc]
    mean := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_2104]
      exact core_arithmetic_eq_zero_of_tendsto_lem tendsto_const_nhds f₀ fun n => (FilteredRingGrading.convex_measure_eq_lem_2104 _).trans (X n).mean
    matrix_linear_eq_lem_3368 := tendsto_nhds_unique (tendsto_eq_lem_238 f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).matrix_linear_eq_lem_3368)
    prop_fld_870 := core_arithmetic_eq_zero_of_tendsto_lem f₀ f₁ fun n => (X n).prop_fld_870
    prop_fld_1788 := core_arithmetic_eq_zero_of_tendsto_lem f₀ h₁ fun n => (X n).prop_fld_1788
    prop_fld_784 := core_arithmetic_eq_zero_of_tendsto_lem h₀ h₁ fun n => (X n).prop_fld_784
    convex_measure_eq_of_lin_indep_zmod_lem_2 := tendsto_nhds_unique (tendsto_eq_lem_238 (artinGaloisDef_74 core_arithmetic_ne_zero_lem_300) f₁)
      ((tendsto_eq_lem_238 f₀ f₁).congr fun n => (X n).convex_measure_eq_of_lin_indep_zmod_lem_2.symm)
    prop_fld_2308 := tendsto_nhds_unique (tendsto_eq_lem_238 (coreArithmeticDef_228 core_arithmetic_eq_lem_8044) h₁)
      ((tendsto_eq_lem_238 h₀ h₁).congr fun n => (X n).prop_fld_2308.symm) }
theorem tendsto_eq_lem_416 (X : ℕ → ConvexMeasureNs34 a) (hc : ∀ m n, ConvexMeasureNs92 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : ConvexMeasureNs34 a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, ConvexMeasureNs92 (X n) W) → ConvexMeasureNs92 Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, core_arithmetic_ne_zero_lem_806 (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(convex_measure_eq_of_tendsto_lem_16 X hf hh).convexMeasureDef_638, hf, hh, fun W hW => core_arithmetic_prop_of_tendsto_lem_10 hf hh hW⟩
theorem Le.convex_measure_prop_of_tendsto_lem_14 {X Y : ℕ → ConvexMeasureNs34 a} {X' Y' : ConvexMeasureNs34 a} (h : ∀ n, Le (X n) (Y n))
    (h_step_hyp_30444 : ∀ m n, ConvexMeasureNs92 (X m) (X n)) (hXY : ∀ m n, ConvexMeasureNs92 (X m) (Y n)) (h_step_hyp_18690 : ∀ m n, ConvexMeasureNs92 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, ConvexMeasureNs92 (D m) (X n) := fun m n => (hD m).convex_measure_eq_lem_5748 (h_step_hyp_30444 m n) (hXY n m).symm
  have h_step_hyp_3816 : ∀ m n, ConvexMeasureNs92 (D m) (Y n) := fun m n => (hD m).convex_measure_eq_lem_5748 (hXY m n) (h_step_hyp_18690 m n)
  have h_eq_hyp_594 : ∀ m n, ConvexMeasureNs92 (D m) (D n) := fun m n => (hD m).convex_measure_eq_lem_5748 (hDX n m).symm (h_step_hyp_3816 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_eq_lem_238 hY.1 hX.2).congr fun n => (hD n).convex_measure_eq_lem_10.1.symm
  obtain ⟨D', hf, hh, hW⟩ := tendsto_eq_lem_416 D h_eq_hyp_594 conv.cauchySeq
  exact ⟨D', (hW X' fun n => (core_arithmetic_prop_of_tendsto_lem_10 hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_eq_lem_238 hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_eq_lem_238 hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem convex_measure_eq_lem_3956 (Q : MatrixLinearNs2836 a) (Q' : MatrixLinearNs2836 (a.comp (tau_2 p))) (h : FilteredRingGrading.ConvexMeasureShiftNs (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : tensorLiouvilleDef_126 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : ConvexMeasureNs34 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, MatrixLinearNs2146 p φ → X.H φ = Q'.F (matrixLinearDef_976 φ) := by
  classical
  have hm : ConvexMeasureNs1212 a Q.F fun φ => if MatrixLinearNs2146 p φ then Q'.F (matrixLinearDef_976 φ) else 0 := {
    prop_fld_178 := Q.prop_fld_178
    prop_fld_2368 g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.IsAbsZmodEqPred2 g), ← matrix_linear_eq_lem_8864 g hφ, ← Q'.prop_fld_178 _ _ (matrix_linear_ne_zero_lem_390 hφ),
        ConvexMeasureNs1594.convex_measure_eq_lem_7254, matrix_linear_eq_lem_12294]
    convex_measure_eq_lem_2454 := Q.convex_measure_eq_lem_2454
    convex_measure_ne_zero_lem_106 c φ hc := by
      by_cases hφ : MatrixLinearNs2146 p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), zmod_eq_lem_392 hc hφ, Q'.convex_measure_eq_lem_2454 c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (zmod_iff_lem_20 hc).1 hφ)]
    mean := Q.mean
    matrix_linear_eq_lem_3368 := by simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using h
    prop_fld_870 := Q.prop_fld_870
    prop_fld_1788 := by simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using h'
    prop_fld_784 := by simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), matrix_linear_eq_lem_8736] using Q'.prop_fld_870
    convex_measure_eq_of_lin_indep_zmod_lem_2 := Q.convex_measure_eq_of_lin_indep_zmod_lem_2
    prop_fld_2308 := by
      simpa only [ite_eq_left (convex_measure_eq_lem_5268 _), ite_eq_left core_arithmetic_eq_lem_8044, matrix_linear_eq_lem_8736, zmod_iff_lem_2]
        using Q'.convex_measure_eq_of_lin_indep_zmod_lem_2 }
  exact ⟨hm.convexMeasureDef_638, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end ConvexMeasureNs34
namespace ConvexMeasureNs552.CoreArithmeticNs3616
open ConvexMeasureNs34
variable {d : ConvexMeasureNs552 a b} {X Y Z : ConvexMeasureNs34 a} {X' Y' Z' : ConvexMeasureNs34 b}
theorem polynomial_rings_prop_lem_2038 (h : d.CoreArithmeticNs3616 X X') : d.WittSubspacePointsNs4 X := by rw [ConvexMeasureNs552.WittSubspacePointsNs4, ← h.1, ← h.2]; exact X'.matrix_linear_eq_lem_3368
theorem F (h : d.CoreArithmeticNs3616 X X') {v} (core_arithmetic_eq_lem_15176 : v ≠ 0) : X'.F v = d.convexMeasureDef_370 (X.F v) :=
  Eqv.F (Y := X.map d h.polynomial_rings_prop_lem_2038) h core_arithmetic_eq_lem_15176
theorem H (h : d.CoreArithmeticNs3616 X X') {φ} (hφ : MatrixLinearNs2146 p φ) : X'.H φ = d.convexMeasureDef_370 (X.H φ) :=
  Eqv.H (Y := X.map d h.polynomial_rings_prop_lem_2038) h hφ
theorem convex_measure_eq_lem_6218 (h : d.CoreArithmeticNs3616 X X') (s) : X'.convex_measure_eq_lem_6218 s = d.convexMeasureDef_370 (X.convex_measure_eq_lem_6218 s) := by
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_300 (matrix_linear_ne_zero_of_zmod_lem_20 s)
  have k := X.matrix_linear_eq_lem_12230.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) hi (matrix_linear_eq_of_zmod_lem_28 s) (.inl (matrix_linear_iff_of_zmod_lem_2.2 rfl))
  rw [ConvexMeasureNs34.convex_measure_eq_lem_6218, h.F (matrix_linear_ne_zero_of_zmod_lem_20 s), h.H (matrix_linear_eq_of_zmod_lem_28 s), convex_measure_eq_lem_5090,
    ← core_arithmetic_eq_lem_21252 d h.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 i) hi k, convex_measure_eq_lem_5090]
  exact (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 _ _).symm
theorem trans {d' : ConvexMeasureNs552 b c} {X'' : ConvexMeasureNs34 c} (h : d.CoreArithmeticNs3616 X X') (h' : d'.CoreArithmeticNs3616 X' X'') :
    (d.trans d').CoreArithmeticNs3616 X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.CoreArithmeticNs3616 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.CoreArithmeticNs3616 Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem convex_measure_eq_lem_100 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Y Y') (hc : ConvexMeasureNs92 X Y) :
    ConvexMeasureNs92 X' Y' ∧ convex_measure_eq_lem_828 X' Y' = convex_measure_eq_lem_828 X Y := by
  have k : ∀ {z}, Y.IsMatrixLinearEqPred1266 0 z → _ := fun hz => convex_measure_eq_lem_402 d.toConvexMeasureNs2184 h'.polynomial_rings_prop_lem_2038 hz
  have f₁ : X'.f 1 = d.convexMeasureDef_370 (X.f 1) := h.F (matrix_linear_ne_zero_lem 1)
  have h₁ : X'.h 1 = d.convexMeasureDef_370 (X.h 1) := h.H (convex_measure_eq_lem_5268 1)
  rw [ConvexMeasureNs92, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, IsMatrixLinearEqPred1266, convex_measure_eq_lem_828, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.CoreArithmeticNs3616 X X') (t : ℝ≥0) : d.CoreArithmeticNs3616 (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 t _).symm,
    (congrArg (t • ·) h.2).trans (convex_measure_eq_lem_6384 d.toConvexMeasureNs2184 t _).symm⟩
theorem core_arithmetic_prop_lem_8 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Y Y') (hs : ConvexMeasureNs1172 X Y Z) (hs' : ConvexMeasureNs1172 X' Y' Z') :
    d.CoreArithmeticNs3616 Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, core_arithmetic_eq_lem_21252 d h'.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, core_arithmetic_eq_lem_23264 d h'.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) hs.1.2.1]⟩
theorem convex_measure_eq_lem_10 (h : d.CoreArithmeticNs3616 X X') (h' : d.CoreArithmeticNs3616 Z Z') (hs : ConvexMeasureNs1172 X Y Z) (hs' : ConvexMeasureNs1172 X' Y' Z') :
    d.CoreArithmeticNs3616 Y Y' :=
  have hc : ConvexMeasureNs92 Z X := (Le.convex_measure_eq_lem_100 ⟨Y, hs⟩).symm
  ⟨by rw [hs'.convex_measure_eq_lem_10.1, hs.convex_measure_eq_lem_10.1, h.2, h'.1, core_arithmetic_eq_lem_23264 d h.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) hc.1],
    by rw [hs'.convex_measure_eq_lem_10.2, hs.convex_measure_eq_lem_10.2, h.1, h'.2, core_arithmetic_eq_lem_21252 d h.polynomial_rings_prop_lem_2038 (convex_measure_eq_lem_5268 0) (core_arithmetic_ne_zero_lem_466 0) hc.2.1]⟩
theorem det_sum_exists_lem (h : d.CoreArithmeticNs3616 X X') : (d.tensor_liouville_le_lem_2 (tau_2 p)).CoreArithmeticNs3616 X.det_sum_exists_lem X'.det_sum_exists_lem :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem tensor_liouville_le_lem_2 (h : d.CoreArithmeticNs3616 X X') (ι) : (d.tensor_liouville_le_lem_2 (polynomial_rings_eq_lem_944 p ι)).CoreArithmeticNs3616 (X.tensor_liouville_le_lem_2 ι) (X'.tensor_liouville_le_lem_2 ι) :=
  ⟨by simpa using h.F (matrix_linear_ne_zero_lem _), by simpa using h.H (convex_measure_eq_lem_5268 _)⟩
end ConvexMeasureNs552.CoreArithmeticNs3616
def MatrixLinearNs2836.ConvexMeasureNs1696 (Q : MatrixLinearNs2836 a) (G : ConvexMeasureNs34 a) : Prop := G.IsMatrixLinearEqPred1266 0 (Q.F (e p 0)) ∧ G.IsMatrixLinearEqPred1266 0 (Q.F (e p 1))
def MatrixLinearNs2836.CoreArithmeticNs2236 (Q : MatrixLinearNs2836 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.convexMeasureDef_370 (primeDef_232 p 0 n) ξ = ξ) → tensorLiouvilleDef_126 (Q.F (e p 0)) ξ ≤ 0
theorem ConvexMeasureNs34.convex_measure_prop_lem_1810 {X G : ConvexMeasureNs34 a} {Q : MatrixLinearNs2836 a} {Q' : MatrixLinearNs2836 (a.comp (tau_2 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.ConvexMeasureNs1696 G) (hQ' : Q'.ConvexMeasureNs1696 G.det_sum_exists_lem) :
    X.ConvexMeasureNs92 G := by
  simp only [MatrixLinearNs2836.ConvexMeasureNs1696, ConvexMeasureNs34.IsMatrixLinearEqPred1266, ConvexMeasureNs34.convex_measure_eq_lem_1302, ConvexMeasureNs34.convex_measure_eq_lem_6280] at hQ'
  rw [ConvexMeasureNs34.ConvexMeasureNs92, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end PlacedTensorLiouville.MatrixLinearNs370
