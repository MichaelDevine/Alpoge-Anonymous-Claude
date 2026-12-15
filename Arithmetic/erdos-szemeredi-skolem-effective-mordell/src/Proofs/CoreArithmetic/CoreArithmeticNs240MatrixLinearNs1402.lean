module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs240
open CoreArithmeticNs1618

structure MatrixLinearNs1402 (A : MatrixLinearNs110) : Type 1 where
  P : Type
  [matrix_linear_mem_lem_2048 : MetricSpace P]
  [mvpoly_poly_eq_lem_1628 : CoreArithmeticNs176 P]
  [absAbsDef_14 : MulAction SchemesCurvesNs400 P]
  [val_fld_2604 : IsIsometricSMul SchemesCurvesNs400 P]
  o : P
  prop_fld_1068 : ∀ g : SchemesCurvesNs400, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] MatrixLinearNs1402.matrix_linear_mem_lem_2048 MatrixLinearNs1402.mvpoly_poly_eq_lem_1628 MatrixLinearNs1402.absAbsDef_14 MatrixLinearNs1402.val_fld_2604

structure MatrixLinearNs1402.CoreArithmeticNs134 {A : MatrixLinearNs110} (T : MatrixLinearNs1402 A) : Prop where
  prop_fld_1510 : ∀ (g : SchemesCurvesNs400) y, T.ν (g • y) = g • T.ν y
  prop_fld_1490 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  prop_fld_1890 : ∀ y, dist (T.ν y) T.o = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
  abs_le_lem_368 : ∀ y, CoreArithmeticNs176.IsConvexMeasureLePred68 (T.b y)
  core_arithmetic_eq_zero_lem_512 : ∀ y, T.b y T.o = 0
  convex_measure_eq_lem_1024 : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  prop_fld_1394 : ∀ (g : SchemesCurvesNs400) y p, T.b (g • y) (g • p) = T.b y p
  core_arithmetic_le_lem_1526 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  core_arithmetic_le_lem_6208 : ∀ y z, CoreArithmeticNs3666.tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ T.b y (T.ν z)
  prop_fld_1284 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ^ 2 - 2 * T.b y p

namespace MatrixLinearNs1402.CoreArithmeticNs134
variable {A : MatrixLinearNs110} {T : MatrixLinearNs1402 A} (h : T.CoreArithmeticNs134)
include h

theorem core_arithmetic_eq_zero_lem_446 : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.prop_fld_1890, FilteredRingGrading.convex_measure_eq_zero_lem_720, CoreArithmeticNs3666.convex_measure_iff_lem_362])

theorem mvpoly_poly_eq_lem_1076 (p : T.P) : T.b 0 p = 0 := by simpa using h.convex_measure_eq_lem_1024 0 0 p

theorem abs_le_lem_290 (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.core_arithmetic_le_lem_1526 y y' p T.o
  have h₂ := h.core_arithmetic_le_lem_1526 y' y p T.o
  have h₃ := h.core_arithmetic_le_lem_1526 y' 0 p q
  have h₄ := h.core_arithmetic_le_lem_1526 y' 0 q p
  simp only [h.core_arithmetic_eq_zero_lem_512, h.mvpoly_poly_eq_lem_1076] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_le_lem_1136 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.mvpoly_poly_eq_lem_1076] using h.abs_le_lem_290 y 0 p p
end MatrixLinearNs1402.CoreArithmeticNs134

variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) (T : ℕ → MatrixLinearNs1402 S.A)

abbrev coreArithmeticDef_2474 := TensorLiouvilleNs184 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev CoreArithmeticNs228 := TensorLiouvilleNs184 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev MatrixLinearNs2860 := TensorLiouvilleNs162 R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}
theorem CoreArithmeticNs228.abs_eventually_lem_22 (g : ProjectiveVarieties) (p : CoreArithmeticNs228 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).prop_fld_1068 (g i), dist_smul]
def CoreArithmeticNs228.matrix_linear_eq_lem_120 (g : ProjectiveVarieties) (p : CoreArithmeticNs228 S T) : CoreArithmeticNs228 S T := ⟨fun i => g i • p.val i, p.abs_eventually_lem_22 g⟩
def CoreArithmeticNs228.ArtinGaloisStruct12 : CoreArithmeticNs228 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem core_arithmetic_eq_lem_11270 (g : ProjectiveVarieties) : ∃ F : MatrixLinearNs2860 S T → MatrixLinearNs2860 S T, ∀ p : CoreArithmeticNs228 S T, F (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.matrix_linear_eq_lem_120 g) :=
  (TensorLiouvilleNs162.convex_measure_eq_lem_2872 (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (CoreArithmeticNs228.ArtinGaloisStruct12.abs_eventually_lem_22 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def coreArithmeticDef_2050 (g : ProjectiveVarieties) : MatrixLinearNs2860 S T → MatrixLinearNs2860 S T := (core_arithmetic_eq_lem_11270 g).choose
theorem core_arithmetic_eq_lem_678 (g : ProjectiveVarieties) (p : CoreArithmeticNs228 S T) : coreArithmeticDef_2050 g (TensorLiouvilleNs162.mk p) = TensorLiouvilleNs162.mk (p.matrix_linear_eq_lem_120 g) := (core_arithmetic_eq_lem_11270 g).choose_spec p
theorem core_arithmetic_eq_lem_18292 (p : MatrixLinearNs2860 S T) : coreArithmeticDef_2050 1 p = p := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  exact (core_arithmetic_eq_lem_678 1 p).trans (TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => one_smul _ (p.val i)))
theorem core_arithmetic_eq_lem_20698 (g h : ProjectiveVarieties) (p : MatrixLinearNs2860 S T) : coreArithmeticDef_2050 (g * h) p = coreArithmeticDef_2050 g (coreArithmeticDef_2050 h p) := by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  rw [core_arithmetic_eq_lem_678, core_arithmetic_eq_lem_678, core_arithmetic_eq_lem_678]
  exact TensorLiouvilleNs162.abs_eventually_lem (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem core_arithmetic_eq_lem_17764 (g : ProjectiveVarieties) : Isometry (coreArithmeticDef_2050 g : MatrixLinearNs2860 S T → MatrixLinearNs2860 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p
  obtain ⟨q, rfl⟩ := TensorLiouvilleNs162.tendsto_surj_abs_eq_lem q
  rw [core_arithmetic_eq_lem_678, core_arithmetic_eq_lem_678, TensorLiouvilleNs162.abs_eq_lem_18, TensorLiouvilleNs162.abs_eq_lem_18]
  simp only [CoreArithmeticNs228.matrix_linear_eq_lem_120, dist_smul]
instance : MulAction ProjectiveVarieties (MatrixLinearNs2860 S T) where
  smul := coreArithmeticDef_2050
  one_smul := core_arithmetic_eq_lem_18292
  mul_smul := core_arithmetic_eq_lem_20698
instance : IsIsometricSMul ProjectiveVarieties (MatrixLinearNs2860 S T) := ⟨core_arithmetic_eq_lem_17764⟩
theorem core_arithmetic_eq_lem_208 (g : ProjectiveVarieties) (p : CoreArithmeticNs228 S T) : g • TensorLiouvilleNs162.mk p = TensorLiouvilleNs162.mk (p.matrix_linear_eq_lem_120 g) := core_arithmetic_eq_lem_678 g p

def IsAbsLePred148 (x : S.convexMeasureDef_686) (p : MatrixLinearNs2860 S T) : ℝ := tendstoDef_26 R.U fun i =>
  (T i).b ((TensorLiouvilleNs162.tendsto_surj_abs_eq_lem x).choose.val i) ((TensorLiouvilleNs162.tendsto_surj_abs_eq_lem p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem abs_le_lem_1832 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [abs_eq_lem_392, abs_eq_lem_392, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).CoreArithmeticNs134)
include H

theorem core_arithmetic_eventually_lem_18 : ∃ F : S.convexMeasureDef_686 → MatrixLinearNs2860 S T, LipschitzWith 1 F ∧
    (∀ y : coreArithmeticDef_2474 S, ∃ p : CoreArithmeticNs228 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : coreArithmeticDef_2474 S) (p : CoreArithmeticNs228 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (TensorLiouvilleNs162.mk y) = TensorLiouvilleNs162.mk p :=
  TensorLiouvilleNs162.tensor_liouville_eventually_of_abs_lem (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.prop_fld_1490 a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.core_arithmetic_eq_zero_lem_446, dist_self, mul_zero]⟩
def IsAbsEventuallyPred10 : S.convexMeasureDef_686 → MatrixLinearNs2860 S T := (core_arithmetic_eventually_lem_18 H).choose
theorem abs_eventually_lem_56 (y : coreArithmeticDef_2474 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (core_arithmetic_eventually_lem_18 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def coreArithmeticDef_2630 (y : coreArithmeticDef_2474 S) : CoreArithmeticNs228 S T := ⟨fun i => (T i).ν (y.val i), abs_eventually_lem_56 H y⟩
theorem core_arithmetic_eq_lem_5394 (y : coreArithmeticDef_2474 S) : IsAbsEventuallyPred10 H (TensorLiouvilleNs162.mk y) = TensorLiouvilleNs162.mk (coreArithmeticDef_2630 H y) :=
  (core_arithmetic_eventually_lem_18 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem tendsto_eq_lem_46 : IsAbsEventuallyPred10 H 0 = TensorLiouvilleNs162.mk CoreArithmeticNs228.ArtinGaloisStruct12 :=
  (core_arithmetic_eventually_lem_18 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.core_arithmetic_eq_zero_lem_446.symm)

theorem tendsto_eq_lem_364 (y : coreArithmeticDef_2474 S) (q : CoreArithmeticNs228 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (IsAbsLePred148 (TensorLiouvilleNs162.mk y) (TensorLiouvilleNs162.mk q))) := by
  set y' := (TensorLiouvilleNs162.tendsto_surj_abs_eq_lem (TensorLiouvilleNs162.mk y)).choose
  set q' := (TensorLiouvilleNs162.tendsto_surj_abs_eq_lem (TensorLiouvilleNs162.mk q)).choose
  have mvpolyPolyMvpolyDef_202 : TensorLiouvilleNs162.mk y' = TensorLiouvilleNs162.mk y := (TensorLiouvilleNs162.tendsto_surj_abs_eq_lem (TensorLiouvilleNs162.mk y)).choose_spec
  have eq : TensorLiouvilleNs162.mk q' = TensorLiouvilleNs162.mk q := (TensorLiouvilleNs162.tendsto_surj_abs_eq_lem (TensorLiouvilleNs162.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (IsAbsLePred148 (TensorLiouvilleNs162.mk y) (TensorLiouvilleNs162.mk q))) := by
    refine tendsto_eq_lem_214 R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (abs_le_lem_1832 i (hi.abs_le_lem_1136 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((TensorLiouvilleNs162.tendsto_abs_iff_lem.1 mvpolyPolyMvpolyDef_202).mul (TensorLiouvilleNs162.tendsto_eq_lem_554 q' CoreArithmeticNs228.ArtinGaloisStruct12)).add
    ((TensorLiouvilleNs162.tendsto_eq_lem_524 y).mul (TensorLiouvilleNs162.tendsto_abs_iff_lem.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.abs_le_lem_290 _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (abs_le_lem_1832 i le_rfl) (abs_le_lem_1832 i le_rfl)

def coreArithmeticDef_2848 : S.ConvexMeasureNs1254 := { B := MatrixLinearNs2860 S T, ν := fun x => IsAbsEventuallyPred10 H x.1, convexMeasureDef_398 := fun x => IsAbsLePred148 x.1 }

end PlacedTensorLiouville.Heights.CoreArithmeticNs240
