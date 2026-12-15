module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace Closed2
variable {T : Closed2} {A B n : T.Sub Unit}

theorem convex_measure_ne_lem_38 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) ⟨A, hA⟩ ⟨B, hB⟩

theorem convex_measure_eq_lem_800 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (core_arithmetic_eq_lem_15176 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 B ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := convex_measure_eq_lem_4124 hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (convex_measure_ne_lem_38 hB hA)

theorem core_arithmetic_le_lem_1474 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem convex_measure_eq_lem_3350 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.tensorPower (-ε) n) n).toReal = ε := by
  have hC := T.prop_fld_1106 _ hn
  have le : n ≤ T.tensorPower (-ε) n := (convex_measure_mem_lem_46 hC).ge.trans (convex_measure_le_lem_3892 (by linarith) hC)
  rw [convex_measure_eq_lem_4124 (tendsto_mem_lem_8 _ hn) hn le, card_eq_lem_554 _ hn]
  simp

theorem convex_measure_le_lem_2650 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.tensorPower (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.tensorPower (-ε) n) n ≠ ∞ := fun ε =>
    convex_measure_ne_lem_38 (tendsto_mem_lem_8 _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.tensorPower (-ε) n) n := fun ε hε => by
    simpa only [T.convex_measure_eq_zero_lem_766 (h ε hε), zero_add] using T.convex_measure_le_lem_2974 A (T.tensorPower (-ε) n) n
  refine core_arithmetic_le_lem_1474 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← convex_measure_eq_lem_3350 hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem Bounded2.tensorPower {φ : ℝ} (h : T.Bounded2 n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.Bounded2 (T.tensorPower t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := convex_measure_le_lem_1412
  exact ⟨(convex_measure_le_lem_3892 (by linarith [le_abs_self t]) ho).trans
      ((core_arithmetic_eq_lem_15122 t φ ho).trans_le ((submodule_abs_le_lem_32 t (T.submodule_lt_lem_10 _ _ ho) hn).2 h.1)),
    ((submodule_abs_le_lem_32 t hn (T.submodule_lt_lem_10 _ _ ho)).2 h.2).trans
      ((core_arithmetic_eq_lem_15122 t (-φ) ho).symm.trans_le (convex_measure_le_lem_3892 (by linarith [neg_abs_le t]) ho))⟩

end Closed2

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {y : FilteredRingGrading 𝔏} {R φ δ : ℝ}

theorem convex_measure_le_lem_688 (hy : y.ConvexMeasureNs78 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (y.step β)) ≤ n) : (v.val_fld_6074 y).pt.1 ≤ n := by
  refine Closed2.core_arithmetic_le_lem_1474 (Closed2.convex_measure_ne_lem_38 (v.val_fld_6074 y).pt.2 hn) fun δ hδ => ?_
  set z := y.convex_measure_prop_lem δ 0 hδ
  have hz : (v.val_fld_6074 z).pt.1 ≤ n := (v.prop_fld_572 z (hy.convex_measure_finite_lem_6 hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((Closed2.submodule_abs_le_lem_32 _ (v.pure _).1 (v.pure _).1).2 (v.IsPolynomialRingsExistsPred102.mono (FilteredRingGrading.convex_measure_le_lem_1326 y hδ β))).trans
        (h β)
  have det_eq_lem_342 : v.T.rel (v.val_fld_6074 y).pt.1 n ≤ v.T.rel (v.val_fld_6074 y).pt.1 (v.val_fld_6074 z).pt.1 := by
    simpa only [v.T.convex_measure_eq_zero_lem_766 hz, add_zero] using v.T.convex_measure_le_lem_2974 _ (v.val_fld_6074 z).pt.1 n
  refine (ENNReal.toReal_mono (Closed2.convex_measure_ne_lem_38 (v.val_fld_6074 y).pt.2 (v.val_fld_6074 z).pt.2) det_eq_lem_342).trans
    <| (Closed2.convex_measure_le_lem_418 _ _).trans <| (v.closed_abs_le_lem_6.dist_le_mul y z).trans ?_
  simpa [v.convex_measure_eq_lem_1214] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y

theorem abs_le_lem_2274 (y y' : FilteredRingGrading 𝔏) {n} (h0 : v.convex_measure_eq_lem_7024 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n Chain2.o := by
  have key := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o h0 v.convex_measure_eq_zero_lem_570
  simp only [v.convex_measure_eq_zero_lem_268, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact FilteredRingGrading.convex_measure_le_lem_4120 v.convex_measure_eq_lem_1214 y y'

theorem abs_le_lem_950 (y : FilteredRingGrading 𝔏) {n n'} (h0 : v.convex_measure_eq_lem_7024 n = 0) (h_deriv_hyp_28 : v.convex_measure_eq_lem_7024 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * norm_integral_eq_of_measurable_lem y * dist n n' := by
  have mvpoly_poly_eq_lem_1076 : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.convex_measure_eq_lem_1024 0 0 0 m
  have key := (v.abs_eq_zero_lem_218 y 0).2.2.2.2 n n' h0 h_deriv_hyp_28
  simp only [mvpoly_poly_eq_lem_1076, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact FilteredRingGrading.convex_measure_le_lem_4120 v.convex_measure_eq_lem_1214 y 0

theorem convex_measure_eq_zero_lem_856 (n : v.T.toConvexMeasureNs1682.X) : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊥) n.pt.1 = 0 := by
  rw [v.matrix_eq_lem_1346]
  exact Closed2.card_abs_eq_zero_lem_12 n.pt.2

theorem convex_measure_eq_zero_lem_1012 {n : v.T.toConvexMeasureNs1682.X} (h0 : v.convex_measure_eq_lem_7024 n = 0) :
    v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊤) n.pt.1 = 0 := by
  have e := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at e
  rw [v.core_arithmetic_eq_lem_14748, e, show v.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 from h0, mul_zero]

theorem abs_le_lem_540 {n : v.T.toConvexMeasureNs1682.X} (hb : v.T.Bounded2 n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S') n.pt.1 - v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.prop_fld_762] using
    Closed2.abs_le_lem_1104 (v.pure S) (v.pure S') (v.IsPolynomialRingsExistsPred102.mono h) n.pt.2 hb

theorem abs_sum_le_lem_116 (hy : y.ConvexMeasureNs78 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toConvexMeasureNs1682.X}
    (h0 : v.convex_measure_eq_lem_7024 n = 0) (hb : v.T.Bounded2 n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (C i)) n.pt.1| ≤
      δ * (2 * dist n Chain2.o + φ) := by
  set z := y.convex_measure_prop_lem δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step (i * δ))) n.pt.1 := by
    rw [v.integral_eq_lem_404 z (hy.convex_measure_finite_lem_6 hδ) n h0]
    exact hy.sum_integral_mem_lem_12 hδ (fun S => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) n.pt.1) (v.convex_measure_eq_zero_lem_856 n)
      (v.convex_measure_eq_zero_lem_1012 h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n Chain2.o :=
    (v.abs_le_lem_2274 y z h0).trans (by
    gcongr; simpa [v.convex_measure_eq_lem_1214] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y)
  have matrix_linear_exists_of_deriv_nat_deg_lem := sum_mem_lem_438 (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at matrix_linear_exists_of_deriv_nat_deg_lem
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_156 a, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 b, v.convex_measure_eq_lem_1214]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step (i * δ))) n.pt.1 - v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.abs_le_lem_540 hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, matrix_linear_exists_of_deriv_nat_deg_lem]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end Place

end PlacedTensorLiouville
