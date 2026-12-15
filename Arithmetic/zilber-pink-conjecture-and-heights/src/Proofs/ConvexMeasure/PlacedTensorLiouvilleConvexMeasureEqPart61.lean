module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNonemptyPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs2216Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart78

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem Closed2.convex_measure_eq_of_cont_lem_38 (T : Closed2) {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (hm : mass_2 𝔏 = 1) (IsPolynomialRingsExistsPred102 : 𝔏 →o T.toCoreArithmeticNs170.Sub Unit)
    (pure : ∀ S, T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)) (prop_fld_762 : ∀ S, T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S) :
    ∃ val_fld_6074 : FilteredRingGrading 𝔏 → T.toConvexMeasureNs1682.X, Continuous val_fld_6074 ∧ ∀ y : FilteredRingGrading 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.tensorPower (-β) (IsPolynomialRingsExistsPred102 (y.step β))) (val_fld_6074 y).pt.1 :=
  Closed2.ConvexMeasureNs744.convex_measure_eq_of_cont_lem_38 ⟨hm, IsPolynomialRingsExistsPred102, pure, prop_fld_762⟩

structure Place (𝔏 : Type) [CoreArithmeticExtendNs4 𝔏] where
  T : Closed2
  convex_measure_eq_lem_1214 : mass_2 𝔏 = 1
  IsPolynomialRingsExistsPred102 : 𝔏 →o T.toCoreArithmeticNs170.Sub Unit
  pure : ∀ S, T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)
  prop_fld_762 : ∀ S, T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S
  B : Set T.toConvexMeasureNs1682.X
  convex_measure_eq_of_closed_lem : ConvexMeasureNs650 B
  val_fld_6074 : FilteredRingGrading 𝔏 → T.toConvexMeasureNs1682.X
  core_arithmetic_le_lem_4640 : ∀ y, val_fld_6074 y ∈ B
  cont_fld : Continuous val_fld_6074
  prop_fld_572 : ∀ y : FilteredRingGrading 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.tensorPower (-β) (IsPolynomialRingsExistsPred102 (y.step β))) (val_fld_6074 y).pt.1

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)
def convex_measure_eq_lem_7024 (n : v.T.toConvexMeasureNs1682.X) : ℝ := v.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1
def nu_2 (y : FilteredRingGrading 𝔏) : v.T.toConvexMeasureNs1682.X := v.val_fld_6074 y.matrix_linear_eq_lem_3254
def b (y : FilteredRingGrading 𝔏) (n : v.T.toConvexMeasureNs1682.X) : ℝ := convexMeasureDef_398 (fun ξ : ℝ≥0 => v.nu_2 (ξ • y)) n
def convexMeasureDef_302 (T : Closed2) (hm : mass_2 𝔏 = 1) (IsPolynomialRingsExistsPred102 : 𝔏 →o T.toCoreArithmeticNs170.Sub Unit)
    (pure : ∀ S, T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S)) (prop_fld_762 : ∀ S, T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = val S) : Place 𝔏 where
  T := T
  convex_measure_eq_lem_1214 := hm
  IsPolynomialRingsExistsPred102 := IsPolynomialRingsExistsPred102
  pure := pure
  prop_fld_762 := prop_fld_762
  B := Set.univ
  convex_measure_eq_of_closed_lem := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨Chain2.o, trivial⟩⟩
  val_fld_6074 := (T.convex_measure_eq_of_cont_lem_38 hm IsPolynomialRingsExistsPred102 pure prop_fld_762).choose
  core_arithmetic_le_lem_4640 _ := trivial
  cont_fld := (T.convex_measure_eq_of_cont_lem_38 hm IsPolynomialRingsExistsPred102 pure prop_fld_762).choose_spec.1
  prop_fld_572 := (T.convex_measure_eq_of_cont_lem_38 hm IsPolynomialRingsExistsPred102 pure prop_fld_762).choose_spec.2

open Closed2.ConvexMeasureNs744

private def pre : v.T.ConvexMeasureNs744 𝔏 := ⟨v.convex_measure_eq_lem_1214, v.IsPolynomialRingsExistsPred102, v.pure, v.prop_fld_762⟩

private theorem cont_eq_lem_24 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) : v.pre.ConvexMeasureNs2106 y.step (v.val_fld_6074 y).pt.1 :=
  v.prop_fld_572 y hy

private theorem convex_measure_eq_of_cont_lem_48 {Y : Type} [MetricSpace Y] {f g : FilteredRingGrading 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : FilteredRingGrading 𝔏, (Set.range y.step).Finite → f y = g y) (y : FilteredRingGrading 𝔏) : f y = g y :=
  congrFun (hf.ext_on FilteredRingGrading.abs_eq_lem_816 hg h) y

theorem core_arithmetic_eq_lem_14748 : v.IsPolynomialRingsExistsPred102 ⊤ = v.T.o := Closed2.ConvexMeasureNs744.core_arithmetic_eq_lem_14748 v.pre
theorem matrix_eq_lem_1346 : v.IsPolynomialRingsExistsPred102 ⊥ = ⊥ := Closed2.ConvexMeasureNs744.matrix_eq_lem_1346 v.pre

theorem closed_abs_le_lem_6 : LipschitzWith 1 v.val_fld_6074 :=
  LipschitzWith.mk_one <| isClosed_property2 (p := fun a a' => dist (v.val_fld_6074 a) (v.val_fld_6074 a') ≤ dist a a')
    FilteredRingGrading.abs_eq_lem_816.denseRange_val
    (isClosed_le ((v.cont_fld.comp continuous_fst).dist (v.cont_fld.comp continuous_snd)) continuous_dist)
    fun a a' => (v.cont_eq_lem_24 a.2).integral_le_lem (v.cont_eq_lem_24 a'.2) (FilteredRingGrading.convex_measure_eq_lem_3180 a.2) (FilteredRingGrading.convex_measure_eq_lem_3180 a'.2)

private theorem matrix_linear_exists_lem_10 (a b : FilteredRingGrading 𝔏) : dist (v.val_fld_6074 a) (v.val_fld_6074 b) ≤ dist a b := by
  simpa using v.closed_abs_le_lem_6.dist_le_mul a b

private theorem convex_measure_eq_lem_294 : v.val_fld_6074 0 = Chain2.o :=
  convex_measure_le_lem_4356 ((IsLUB.unique (v.cont_eq_lem_24 FilteredRingGrading.convex_measure_lt_lem_4) convex_measure_mem_lem_194).trans convex_measure_eq_lem_6564.symm)

private theorem convex_measure_eq_lem_1764 (y : FilteredRingGrading 𝔏) : dist (v.val_fld_6074 y) Chain2.o = norm_integral_eq_of_measurable_lem y :=
  convex_measure_eq_of_cont_lem_48 (v.cont_fld.dist continuous_const)
    (continuous_id.dist continuous_const) (fun _ hy => (v.cont_eq_lem_24 hy).convex_measure_eq_lem_6998 (FilteredRingGrading.convex_measure_eq_lem_3180 hy)) y

private theorem convex_measure_eq_lem_746 (y : FilteredRingGrading 𝔏) : CoreArithmeticNs1718 (fun ξ : ℝ≥0 => v.val_fld_6074 (ξ • y)) (norm_integral_eq_of_measurable_lem y) := fun s t => by
  refine le_antisymm ((v.matrix_linear_exists_lem_10 _ _).trans_eq (CoreArithmeticNs3666.convex_measure_eq_lem_4008 y s t)) ?_
  have h := abs_dist_sub_le (v.val_fld_6074 (s • y)) (v.val_fld_6074 (t • y)) Chain2.o
  rwa [v.convex_measure_eq_lem_1764, v.convex_measure_eq_lem_1764, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_6884, ← sub_mul, abs_mul,
    abs_of_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y), mul_comm] at h

private theorem convex_measure_eq_lem_3856 (ξ : ℝ≥0) (y : FilteredRingGrading 𝔏) : v.nu_2 (ξ • y) = v.val_fld_6074 (ξ • y.matrix_linear_eq_lem_3254) :=
  congrArg v.val_fld_6074 (FilteredRingGrading.abs_eq_lem_792 ξ y)

private theorem convex_measure_eq_lem_7666 (y : FilteredRingGrading 𝔏) : CoreArithmeticNs1718 (fun ξ : ℝ≥0 => v.nu_2 (ξ • y)) (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  simpa only [v.convex_measure_eq_lem_3856] using v.convex_measure_eq_lem_746 y.matrix_linear_eq_lem_3254

private theorem integral_eq_zero_lem_18 (y : FilteredRingGrading 𝔏) : v.nu_2 ((0 : ℝ≥0) • y) = Chain2.o := by
  rw [v.convex_measure_eq_lem_3856, CoreArithmeticNs3666.zero_smul', v.convex_measure_eq_lem_294]

private theorem convex_measure_eq_lem_3558 (y : FilteredRingGrading 𝔏) (n : v.T.toConvexMeasureNs1682.X) :
    v.b y n = convexMeasureDef_398 (fun ξ : ℝ≥0 => v.val_fld_6074 (ξ • y.matrix_linear_eq_lem_3254)) n :=
  congrArg (convexMeasureDef_398 · n) (funext fun ξ => v.convex_measure_eq_lem_3856 ξ y)

theorem convex_measure_eq_lem_324 (y : FilteredRingGrading 𝔏) : v.convex_measure_eq_lem_7024 (v.val_fld_6074 y) = y.integrable_integral_eq_of_tendsto_lem :=
  convex_measure_eq_of_cont_lem_48 (f := fun y => v.convex_measure_eq_lem_7024 (v.val_fld_6074 y)) (Chain2.cont_eq_lem_156.comp v.cont_fld) FilteredRingGrading.cont_eq_lem_164
    (fun y hy => by rw [convex_measure_eq_lem_7024, (v.cont_eq_lem_24 hy).convex_measure_eq_lem_7024 (FilteredRingGrading.convex_measure_eq_lem_3180 hy), (FilteredRingGrading.convex_measure_eq_lem_3180 hy).integral_eq_lem_234]) y

theorem convex_measure_eq_lem_3794 (y : FilteredRingGrading 𝔏) (c : ℝ) : (v.val_fld_6074 (y.convex_measure_eq_lem_126 c)).pt.1 = v.T.tensorPower (-c) (v.val_fld_6074 y).pt.1 := by
  have e : v.val_fld_6074 (y.convex_measure_eq_lem_126 c) = (v.val_fld_6074 y).shift c := by
    refine convex_measure_eq_of_cont_lem_48 (f := fun y => v.val_fld_6074 (y.convex_measure_eq_lem_126 c)) (g := fun y => (v.val_fld_6074 y).shift c)
      (v.cont_fld.comp (FilteredRingGrading.cont_eq_lem_338 c).continuous)
      ((Isometry.of_dist_eq fun F G => Chain2.convex_measure_eq_lem_702 c F G).continuous.comp v.cont_fld) (fun y hy => ?_) y
    refine convex_measure_le_lem_4356 (IsLUB.unique (v.cont_eq_lem_24 (FilteredRingGrading.convex_measure_eq_lem_798 hy c)) ?_)
    rw [Chain2.convex_measure_mem_lem_274, convex_measure_eq_lem_2992]
    exact (v.cont_eq_lem_24 hy).tensorPower (FilteredRingGrading.convex_measure_eq_lem_3180 hy) c
  rw [e, Chain2.convex_measure_mem_lem_274, convex_measure_eq_lem_2992]

theorem convex_measure_eq_lem_2114 (y : FilteredRingGrading 𝔏) : (v.nu_2 y).pt.1 = v.T.tensorPower y.integrable_integral_eq_of_tendsto_lem (v.val_fld_6074 y).pt.1 := by
  show (v.val_fld_6074 (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem))).pt.1 = _
  rw [convex_measure_eq_lem_3794, neg_neg]

theorem convex_measure_mem_lem_26 : v.nu_2 0 = Chain2.o := (congrArg v.val_fld_6074 FilteredRingGrading.convex_measure_eq_zero_lem_720).trans v.convex_measure_eq_lem_294

theorem convex_measure_eq_zero_lem_1016 (y : FilteredRingGrading 𝔏) : v.nu_2 y ∈ v.B := v.core_arithmetic_le_lem_4640 _

theorem convex_measure_eq_zero_lem_570 : v.convex_measure_eq_lem_7024 Chain2.o = 0 := by rw [← v.convex_measure_eq_lem_294, convex_measure_eq_lem_324, FilteredRingGrading.convex_measure_eq_zero_lem_854]

theorem integral_eq_lem_404 (y : FilteredRingGrading 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.convex_measure_eq_lem_7024 n = 0) :
    v.b y n = ∫ β, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step β)) n.pt.1 := by
  have hc : (Set.range y.matrix_linear_eq_lem_3254.step).Finite := FilteredRingGrading.convex_measure_eq_lem_798 hy _
  have h_deriv_hyp_28 : v.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 := h0
  rw [v.convex_measure_eq_lem_3558, integral_eq_lem_344 (P := v.pre) hc (fun ξ => v.cont_eq_lem_24 (FilteredRingGrading.abs_eq_lem_826 hc ξ))
    (v.convex_measure_eq_lem_746 y.matrix_linear_eq_lem_3254) (by rw [CoreArithmeticNs3666.zero_smul', v.convex_measure_eq_lem_294]) n]
  simp only [IsConvexMeasureEqZeroPred24, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_412, h_deriv_hyp_28, ite_self, sub_zero]
  exact integral_sub_right_eq_self (fun β => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step β)) n.pt.1) (-y.integrable_integral_eq_of_tendsto_lem)

theorem abs_eq_zero_lem_218 (y y' : FilteredRingGrading 𝔏) : dist (v.nu_2 y) (v.nu_2 y') ≤ dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 ∧ v.convex_measure_eq_lem_7024 (v.nu_2 y) = 0 ∧
    CoreArithmeticNs1718 (fun ξ : ℝ≥0 => v.nu_2 (ξ • y)) (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) ∧ v.nu_2 ((0 : ℝ≥0) • y) = Chain2.o ∧
    ∀ n n', v.convex_measure_eq_lem_7024 n = 0 → v.convex_measure_eq_lem_7024 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 * dist n n' := by
  refine ⟨v.matrix_linear_exists_lem_10 _ _, (v.convex_measure_eq_lem_324 _).trans (FilteredRingGrading.convex_measure_eq_zero_lem_532 v.convex_measure_eq_lem_1214 _), v.convex_measure_eq_lem_7666 y, v.integral_eq_zero_lem_18 y,
    fun n n' _ _ => (v.convex_measure_eq_lem_7666 y).abs_le_lem_1880 (v.convex_measure_eq_lem_7666 y') (fun t => ?_) n n'⟩
  rw [v.convex_measure_eq_lem_3856, v.convex_measure_eq_lem_3856, mul_comm, ← CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  exact v.matrix_linear_exists_lem_10 _ _

theorem convex_measure_eq_zero_lem_268 (y : FilteredRingGrading 𝔏) : v.b y Chain2.o = 0 := by
  rw [b, ← v.integral_eq_zero_lem_18 y]
  exact core_arithmetic_eq_zero_lem_830 _

theorem convex_measure_eq_lem_1024 (ξ : ℝ≥0) (c : ℝ) (y : FilteredRingGrading 𝔏) (n) : v.b ((ξ • y).convex_measure_eq_lem_126 c) n = ξ * v.b y n := by
  rw [v.convex_measure_eq_lem_3558, v.convex_measure_eq_lem_3558, FilteredRingGrading.convex_measure_eq_lem_6644 v.convex_measure_eq_lem_1214, FilteredRingGrading.abs_eq_lem_792,
    ← CoreArithmeticNs1718.abs_lt_lem_280 (v.convex_measure_eq_lem_746 y.matrix_linear_eq_lem_3254) ξ n]
  simp only [mul_smul]

theorem abs_le_lem_368 (y : FilteredRingGrading 𝔏) : IsConvexMeasureLePred68 (v.b y) := by
  unfold b
  exact convex_measure_le_lem_2448 (v.convex_measure_eq_lem_7666 y)

theorem abs_le_lem_1136 (y : FilteredRingGrading 𝔏) (n) : |v.b y n| ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n Chain2.o := by
  simpa only [← b.eq_1, convex_measure_eq_zero_lem_268, sub_zero] using (v.convex_measure_eq_lem_7666 y).cont_abs_le_lem_4 n Chain2.o

theorem abs_eq_zero_lem_38 (y : FilteredRingGrading 𝔏) : dist (v.nu_2 y) Chain2.o = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := v.convex_measure_eq_lem_1764 y.matrix_linear_eq_lem_3254

theorem abs_eq_zero_lem_220 : ConvexMeasureNs650 {n ∈ v.B | v.convex_measure_eq_lem_7024 n = 0} :=
  v.convex_measure_eq_of_closed_lem.convex_measure_eq_lem_2 (Chain2.abs_eq_zero_lem_220 ⟨Chain2.o, v.convex_measure_eq_zero_lem_570⟩)
    ⟨Chain2.o, v.convex_measure_mem_lem_26 ▸ v.convex_measure_eq_zero_lem_1016 0, v.convex_measure_eq_zero_lem_570⟩

private theorem core_arithmetic_le_lem_2504 (u w : FilteredRingGrading 𝔏) : tensorLiouvilleDef_126 u w ≤ convexMeasureDef_398 (fun ξ : ℝ≥0 => v.val_fld_6074 (ξ • u)) (v.val_fld_6074 w) := by
  have convex_measure_eq_lem_4730 := v.convex_measure_eq_lem_746 u
  have lim := (tendsto_abs_eq_zero_lem (norm_integral_eq_of_measurable_lem w ^ 2)).const_sub (tensorLiouvilleDef_126 u w)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (convex_measure_eq_lem_4730.tendsto_le_lem_4 _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have sq := pow_le_pow_left₀ dist_nonneg (v.matrix_linear_exists_lem_10 w (t • u)) 2
  rw [CoreArithmeticNs3666.abs_le_lem_16 w, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064, CoreArithmeticNs3666.convex_measure_eq_lem_500 w u] at sq
  rw [tendstoDef_14, CoreArithmeticNs1718.core_arithmetic_lt_lem_640 convex_measure_eq_lem_4730, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem convex_measure_eq_zero_lem_526 (y z : FilteredRingGrading 𝔏) : tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ v.b y (v.nu_2 z) ∧ ∀ n, v.convex_measure_eq_lem_7024 n = 0 →
    dist n (v.nu_2 y) ^ 2 ≤ dist n Chain2.o ^ 2 + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 - 2 * v.b y n :=
  ⟨v.convex_measure_eq_lem_3558 y _ ▸ v.core_arithmetic_le_lem_2504 _ _, fun n _ => by
    simpa only [one_smul, v.integral_eq_zero_lem_18, ← b.eq_1] using (v.convex_measure_eq_lem_7666 y).core_arithmetic_le_lem_2872 n⟩

theorem convex_measure_eq_of_cont_lem_46 (g : v.T.toConvexMeasureNs1682.X → v.T.toConvexMeasureNs1682.X) (hg : Isometry g) (γ : FilteredRingGrading 𝔏 → FilteredRingGrading 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.matrix_linear_eq_lem_3254 = (γ y).matrix_linear_eq_lem_3254)
    (h : ∀ y, (Set.range y.step).Finite → v.val_fld_6074 (γ y) = g (v.val_fld_6074 y)) (y : FilteredRingGrading 𝔏) (n) :
    v.nu_2 (γ y) = g (v.nu_2 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hu : ∀ w, v.nu_2 (γ w) = g (v.nu_2 w) := fun w => (congrArg v.val_fld_6074 (hc w)).symm.trans
    (convex_measure_eq_of_cont_lem_48 (v.cont_fld.comp hγ) (hg.continuous.comp v.cont_fld) h _)
  refine ⟨hu y, ?_⟩
  simp only [b, ← hs, hu]
  exact core_arithmetic_eq_lem_600 hg _ n
end Place

end PlacedTensorLiouville
