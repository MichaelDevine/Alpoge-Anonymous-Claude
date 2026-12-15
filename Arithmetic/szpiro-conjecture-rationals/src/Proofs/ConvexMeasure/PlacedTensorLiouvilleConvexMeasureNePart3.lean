module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart13
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExists
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace Closed2
variable {T : Closed2} {A B n : T.Sub Unit}

theorem convex_measure_ne_lem_38 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.convex_measure_le_lem_2974 A _ B)

theorem convex_measure_eq_lem_800 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (core_arithmetic_eq_lem_15176 : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 B ≤ T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.convex_measure_eq_lem_3082 Unit lt).not_ge core_arithmetic_eq_lem_15176)

theorem core_arithmetic_le_lem_1474 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem convex_measure_eq_lem_3350 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.tensorPower (-ε) n) n).toReal = ε := by
  have hC := T.prop_fld_1106 _ hn
  have le : n ≤ T.tensorPower (-ε) n := (convex_measure_mem_lem_46 hC).ge.trans (convex_measure_le_lem_3892 (by linarith) hC)
  have := convex_measure_eq_lem_4834 (tendsto_mem_lem_8 (-ε) hn) hn
  rw [IsArtinGaloisLtPred2, T.convex_measure_eq_zero_lem_766 le, card_eq_lem_554 _ hn] at this
  simpa using this

theorem convex_measure_le_lem_2650 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.tensorPower (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.tensorPower (-ε) n) n := fun ε hε =>
    (T.convex_measure_le_lem_2974 A _ n).trans (by rw [T.convex_measure_eq_zero_lem_766 (h ε hε), zero_add])
  have fin := fun ε => convex_measure_ne_lem_38 (tendsto_mem_lem_8 (-ε) hn) hn
  exact core_arithmetic_le_lem_1474 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (convex_measure_eq_lem_3350 hn hε.le).le

theorem Bounded2.tensorPower {φ : ℝ} (h : T.Bounded2 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.Bounded2 (T.tensorPower t n) (φ + |t|) := by
  have ho := fun s => T.submodule_lt_lem_10 s _ (convex_measure_le_lem_1412 (T := T))
  constructor
  · refine (convex_measure_le_lem_3892 (show t + φ ≤ _ by linarith [le_abs_self t]) convex_measure_le_lem_1412).trans ?_
    rw [core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_1412]
    exact (submodule_abs_le_lem_32 t (ho _) hn).2 h.1
  · refine le_trans ?_ (convex_measure_le_lem_3892 (show _ ≤ t + -φ by linarith [neg_abs_le t]) convex_measure_le_lem_1412)
    rw [core_arithmetic_eq_lem_15122 _ _ convex_measure_le_lem_1412]
    exact (submodule_abs_le_lem_32 t hn (ho _)).2 h.2
end Closed2

namespace Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {y : FilteredRingGrading 𝔏} {R φ δ : ℝ}

theorem convex_measure_le_lem_688 (hy : y.ConvexMeasureNs78 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.tensorPower (-β) (v.IsPolynomialRingsExistsPred102 (y.step β)) ≤ n) : (v.val_fld_6074 y).pt.1 ≤ n := by
  refine Closed2.core_arithmetic_le_lem_1474 (Closed2.convex_measure_ne_lem_38 (v.val_fld_6074 y).pt.2 hn) fun δ hδ => ?_
  have le : (v.val_fld_6074 (y.convex_measure_prop_lem δ 0 hδ)).pt.1 ≤ n := by
    refine (v.prop_fld_572 _ (hy.convex_measure_finite_lem_6 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((Closed2.submodule_abs_le_lem_32 _ (v.pure _).1 (v.pure _).1).2 (v.IsPolynomialRingsExistsPred102.mono (FilteredRingGrading.convex_measure_le_lem_1326 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.val_fld_6074 y).pt.1 n ≤ v.T.rel (v.val_fld_6074 y).pt.1 (v.val_fld_6074 (y.convex_measure_prop_lem δ 0 hδ)).pt.1 :=
    (v.T.convex_measure_le_lem_2974 _ _ n).trans (by rw [v.T.convex_measure_eq_zero_lem_766 le, add_zero])
  have h₂ := v.closed_abs_le_lem_6.dist_le_mul y (y.convex_measure_prop_lem δ 0 hδ)
  have h₃ := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y
  rw [v.convex_measure_eq_lem_1214, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (Closed2.convex_measure_ne_lem_38 (v.val_fld_6074 y).pt.2 (v.val_fld_6074 _).pt.2) h₁).trans
    ((Closed2.convex_measure_le_lem_418 _ _).trans (h₂.trans h₃))

theorem abs_le_lem_2274 (y y' : FilteredRingGrading 𝔏) {n} (h0 : v.convex_measure_eq_lem_7024 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n Chain2.o := by
  have h := (v.abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o h0 v.convex_measure_eq_zero_lem_570
  rw [v.convex_measure_eq_zero_lem_268, v.convex_measure_eq_zero_lem_268, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.convex_measure_le_lem_4120 v.convex_measure_eq_lem_1214 y y') dist_nonneg)

theorem abs_le_lem_950 (y : FilteredRingGrading 𝔏) {n n'} (h0 : v.convex_measure_eq_lem_7024 n = 0) (h_deriv_hyp_28 : v.convex_measure_eq_lem_7024 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * norm_integral_eq_of_measurable_lem y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.convex_measure_eq_lem_1024 0 0 0 n
  have h := (v.abs_eq_zero_lem_218 y 0).2.2.2.2 n n' h0 h_deriv_hyp_28
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.convex_measure_le_lem_4120 v.convex_measure_eq_lem_1214 y 0) dist_nonneg)

theorem convex_measure_eq_zero_lem_856 (n : v.T.toConvexMeasureNs1682.X) : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊥) n.pt.1 = 0 := by
  rw [v.matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem convex_measure_eq_zero_lem_1012 {n : v.T.toConvexMeasureNs1682.X} (h0 : v.convex_measure_eq_lem_7024 n = 0) : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊤) n.pt.1 = 0 := by
  have := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at this
  rw [v.core_arithmetic_eq_lem_14748, this]
  exact mul_eq_zero_of_right _ h0

theorem abs_le_lem_540 {n : v.T.toConvexMeasureNs1682.X} (hb : v.T.Bounded2 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S') n.pt.1 - v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.prop_fld_762, ← v.prop_fld_762]
  exact Closed2.abs_le_lem_1104 (v.pure S) (v.pure S') (v.IsPolynomialRingsExistsPred102.mono h) n.pt.2 hb

theorem abs_sum_le_lem_116 (hy : y.ConvexMeasureNs78 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toConvexMeasureNs1682.X} (h0 : v.convex_measure_eq_lem_7024 n = 0)
    (hb : v.T.Bounded2 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (C i)) n.pt.1| ≤
      δ * (2 * dist n Chain2.o + φ) := by
  have h₁ := v.abs_le_lem_2274 y (y.convex_measure_prop_lem δ 0 hδ) h0
  have h₂ := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ y
  rw [v.convex_measure_eq_lem_1214, Real.sqrt_one, mul_one] at h₂
  rw [v.integral_eq_lem_404 _ (hy.convex_measure_finite_lem_6 hδ) n h0, hy.sum_integral_mem_lem_12 hδ (fun S => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) n.pt.1)
    (v.convex_measure_eq_zero_lem_856 n) (v.convex_measure_eq_zero_lem_1012 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (C i)) n.pt.1| ≤ φ := by
    have matrix_linear_exists_of_deriv_nat_deg_lem := sum_mem_lem_438 (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at matrix_linear_exists_of_deriv_nat_deg_lem
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.abs_le_lem_540 hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (ConvexMeasureNs2062.convex_measure_le_lem_2072 (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, matrix_linear_exists_of_deriv_nat_deg_lem]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_156 (y.step ((-K + 1 : ℤ) * δ)), CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (y.step ((K + 1 : ℤ) * δ)),
            v.convex_measure_eq_lem_1214]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := Chain2.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end Place

end PlacedTensorLiouville
