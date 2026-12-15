module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2076MeasurableExists14
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure614
public import Proofs.ConvexMeasure.ConvexMeasureNs170ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1640LogLe236
public import Proofs.ConvexMeasure.ArtinGaloisNs1612ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs930
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

namespace ConvexMeasureNs1398

theorem convex_measure_eq_lem_6976 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 m a) (hmn : m ≤ n) : ConvexMeasureNs1910 n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def deriv_supp_norm_eq_zero_lem (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (IsExpAbsLePred6 h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem measurable_exp_eq_lem_4 (h η : ℝ) (k₀ : ℤ) : MeasurableSet (IsExpAbsLePred6 h η k₀) := by
  have : IsExpAbsLePred6 h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (logDef_50 η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem convex_measure_lt_lem_48 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : ConvexMeasureNs1910 n (deriv_supp_norm_eq_zero_lem h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold deriv_supp_norm_eq_zero_lem
    split_ifs
    · exact (measurable_const.indicator (measurable_exp_eq_lem_4 h η k₀))
    · exact measurable_const
  · unfold deriv_supp_norm_eq_zero_lem
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold deriv_supp_norm_eq_zero_lem
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold deriv_supp_norm_eq_zero_lem
    rw [if_neg (by omega)]
    rfl

theorem log_le_of_exp_prime_lem (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (h_le_hyp_10286 : 1 ≤ Θ) :
    (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (logDef_50 η * η) with hB
  have h_ne_zero_hyp_1368 : 0 < A := by positivity
  have h_le_hyp_6660 : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have h_step_hyp_17040 : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (logDef_50 η : ℝ) * η < Real.log 2 + η := by
    have h1 : (logDef_50 η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : IsExpAbsLePred6 h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : zmodDef_38 p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀) ≤ (zmodDef_38 p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := AnalyticZeroFree.ConvexMeasureNs1640.log_le_lem_236 p h_ne_zero_hyp_1368 hAB
    have diff_on_diff_exists_lem_8 : Real.log (B / A) = (logDef_50 η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (zmodDef_38 p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div h_ne_zero_hyp_1368).2 hAB)
      rw [measureReal_def]
      calc ((zmodDef_38 p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : IsExpAbsLePred6 h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
    linarith

theorem convex_measure_le_of_prime_lem_24 (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    AnalyticZeroFree.Cone.finrankSubmoduleLogDef p n (a + deriv_supp_norm_eq_zero_lem h η r k₀) a ≤ r * ((10 * η) ^ 2 * (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀)) := by
  unfold AnalyticZeroFree.Cone.finrankSubmoduleLogDef
  have h_abs_hyp_36 : ∀ m ∈ Finset.range n, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + deriv_supp_norm_eq_zero_lem h η r k₀) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have matrix_linear_exists_lem_288 : ∀ μ, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + deriv_supp_norm_eq_zero_lem h η r k₀) m)) μ : ℝ) - (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) μ) ^ 2 ≤
        (IsExpAbsLePred6 h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases h_step_hyp_47430 : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
      · have e1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + deriv_supp_norm_eq_zero_lem h η r k₀) m) μ = a m μ + deriv_supp_norm_eq_zero_lem h η r k₀ m μ := by
          simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, h_step_hyp_47430]
        have e2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ = a m μ := by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, h_step_hyp_47430]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ IsExpAbsLePred6 h η k₀
        · by_cases hm : m < r
          · simp [deriv_supp_norm_eq_zero_lem, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [deriv_supp_norm_eq_zero_lem, hm, hw, Set.indicator_apply, hc]
        · simp [deriv_supp_norm_eq_zero_lem, hw, Set.indicator_apply]
      · have e1 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + deriv_supp_norm_eq_zero_lem h η r k₀) m) μ = 0 := by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, h_step_hyp_47430]
        have e2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ = 0 := by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, h_step_hyp_47430]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4
    have hint : Integrable (fun μ => (IsExpAbsLePred6 h η k₀).indicator (fun _ => c) μ) (zmodDef_38 p) :=
      (integrable_const c).indicator (measurable_exp_eq_lem_4 h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
    rw [integral_indicator_const _ (measurable_exp_eq_lem_4 h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + deriv_supp_norm_eq_zero_lem h η r k₀) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀) else 0) :=
        Finset.sum_le_sum h_abs_hyp_36
    _ = r * ((10 * η) ^ 2 * (zmodDef_38 p).real (IsExpAbsLePred6 h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ConvexMeasureNs1398

open ConvexMeasureNs1398 in
theorem zmod_prop_lem_36 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      dist ((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ •
          CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => IsExpPrimeLePred h η β r k₀ i) E (some 0))
        (CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => fun l => (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.val_fld_6058
  have hβ := hN.val_fld_5168
  have hr1 := hN.prop_fld_2116
  have h_le_hyp_14322 : η ≤ 1 / 2000 := by have := hN.prop_fld_1322; have := hN.prop_fld_1198; linarith
  have h_le_hyp_1548 : η ≤ 1 / 50 := by linarith
  have h_le_hyp_11928 : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.prop_fld_1198]
    linarith [hR.prop_fld_358]
  have hrn : r ≤ sc.n := hR.r_le
  have h_step_hyp_38058 : 0 ≤ 10 * η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → AbsAbsStruct (convexMeasureDef_68 β r), CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold CoreArithmeticNs32.primeZmodDef_48; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change norm_integral_eq_of_measurable_lem _ ≤ _
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    have : norm_integral_eq_of_measurable_lem (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact h_step_hyp_38058
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : towerBound → Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (convexMeasureDef_68 β r + 1))) (Equiv.refl _))
  have hT : ∀ a : AbsAbsStruct (convexMeasureDef_68 β r), CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      IsAbsZmodPropPred8 S sc.n a Z (some 0) := by
    intro a
    unfold CoreArithmeticNs32.primeZmodDef_48
    simp only [h7, ↓reduceDIte]
    simp [core_arithmetic_prop_lem_1546, convex_measure_eq_lem_2852, hS, h_step_hyp_32496]
  set s : AbsAbsStruct (convexMeasureDef_68 β r) := fun l => (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).convex_measure_eq_lem_2594 h η with hs
  set b : AbsAbsStruct (convexMeasureDef_68 β r) := fun _ => deriv_supp_norm_eq_zero_lem h η r k₀ with hb
  have h_sum_hyp_338 : IsConvexMeasureEqPred56 sc.n s := fun l => convex_measure_eq_lem_6976 (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem _
    (convex_measure_prop_lem_808 hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη h_le_hyp_1548).1 hrn
  have h_step_hyp_6868 : IsConvexMeasureEqPred56 sc.n b := fun _ => convex_measure_lt_lem_48 h η k₀ hrn
  have h_step_hyp_57168 : IsConvexMeasureEqPred56 sc.n (s + b) := fun l => AnalyticZeroFree.ConvexMeasureNs170.convex_measure_eq_lem_3072 (h_sum_hyp_338 l) (h_step_hyp_6868 l)
  have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by
    unfold convexMeasureDef_276; exact_mod_cast (by omega : 0 < convexMeasureDef_68 β r + 2 * r)
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < convexMeasureDef_756 h * convexMeasureDef_276 β r := by unfold convexMeasureDef_756; positivity
  set matrix_linear_le_lem_2088 : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r with polynomial_rings_le_lem_24
  have h_eq_hyp_4938 : (matrix_linear_le_lem_2088 : ℝ) = 3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by
    rw [polynomial_rings_le_lem_24, NNReal.coe_mul, convexMeasureDef_648, Real.coe_toNNReal _ matrix_linear_exists_lem_1318.le]; push_cast; ring
  have h_ne_zero_hyp_162 : matrix_linear_le_lem_2088 ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [h_eq_hyp_4938, NNReal.coe_zero] at this
    linarith
  have hm : IsExpPrimeLePred h η β r k₀ i = matrix_linear_le_lem_2088 • (s + b) := by
    have h_step_hyp_31410 : 0 ≤ 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := by nlinarith [matrix_linear_exists_lem_1318]
    have h_le_hyp_1314 : 0 ≤ 30 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) * η := by have := mul_pos matrix_linear_exists_lem_1318 hη; nlinarith
    have h_le_hyp_8254 : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ IsExpAbsLePred6 h η k₀ <;>
      simp [IsExpPrimeLePred, hs, hb, deriv_supp_norm_eq_zero_lem, hj, hw, Set.indicator_apply, h_eq_hyp_4938, max_eq_left h_step_hyp_31410, max_eq_left h_le_hyp_1314,
        max_eq_left h_le_hyp_8254] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have h_le_hyp_7224 : IsConvexMeasureEqPred56 sc.n (IsExpPrimeLePred h η β r k₀ i) := by
    rw [hm]; exact fun l => AnalyticZeroFree.ConvexMeasureNs1094.convex_measure_eq_lem_4182 (h_step_hyp_57168 l) matrix_linear_le_lem_2088
  have hL : matrix_linear_le_lem_2088⁻¹ • IsAbsZmodPropPred8 S sc.n (IsExpPrimeLePred h η β r k₀ i) Z (some 0) = IsAbsZmodPropPred8 S sc.n (s + b) Z (some 0) := by
    rw [← convex_measure_eq_lem_6202 S h_le_hyp_7224 matrix_linear_le_lem_2088⁻¹ IsConvexMeasureExistsPred82, hm, smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_162, one_smul]
  rw [hT, hT, hL]
  have hd := ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076.sum_eq_lem_2230 S IsConvexMeasureExistsPred82 h_step_hyp_57168 h_sum_hyp_338 (some 0)
  have h_le_hyp_860 := log_le_of_exp_prime_lem (P : ℕ) hh hη hR.exp_le_of_log_lem_10 (by linarith)
  have h_lt_hyp_1494 : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have artin_galois_le_lem_3434 : ∀ l, AnalyticZeroFree.Cone.finrankSubmoduleLogDef (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : AnalyticZeroFree.Cone.finrankSubmoduleLogDef (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (zmodDef_38 (P : ℕ)).real (IsExpAbsLePred6 h η k₀)) :=
      convex_measure_le_of_prime_lem_24 (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_le_hyp_860.trans h_lt_hyp_1494) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (IsAbsZmodPropPred8 S sc.n (s + b) Z (some 0)) (IsAbsZmodPropPred8 S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (convexMeasureDef_68 β r + 1)) := by
    rw [hd]
    calc ∑ l, AnalyticZeroFree.Cone.finrankSubmoduleLogDef (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => artin_galois_le_lem_3434 l
      _ = (10 * η) ^ 2 * (r * Θ * (convexMeasureDef_68 β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs930
