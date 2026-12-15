module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

namespace ConvexMeasureNs1800

theorem log_exp_le_lem_50 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem log_le_lem_1294 {T : ℝ} (hT : 100 ≤ T)
    (h_card_lt_hyp : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have val_fld_2864 : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_le_hyp_15048 : 0 ≤ lo := Real.rpow_nonneg val_fld_2864.le _
  have hL := log_exp_le_lem_50 hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp h_le_hyp_15048
  have polynomial_rings_eq_lem_774 : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have norm_le_lem_540 : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans polynomial_rings_eq_lem_774)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast polynomial_rings_eq_lem_1442, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) polynomial_rings_eq_lem_774
  · have h_step_hyp_2120 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log polynomial_rings_eq_lem_1442 hle).trans (Real.log_exp _).le
    linarith

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_le_of_measurable_zmod_lem_2 (hT : IsTendstoEqPred20 sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : ZmodLogZmodStruct w sc r a} (hζ : AbsZmodStruct2 ζ) {X : towerBound → ZMod r} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.combinatorics_graph_le_lem_1604⟩
  have hg : sumIntegralDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (log_le_of_measurable_lem_4 ha h1 h_le_hyp_11368 hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.finrank_abs_zmod_eq_lem X hX)).2
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end ConvexMeasureNs1800

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem convex_measure_le_of_zmod_lem_100 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {ζ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g)} (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ)
    {Z : towerBound → ZMod q} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    norm_integral_eq_of_measurable_lem (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.polynomial_rings_exists_lem_300
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_20778, h_log_le_hyp_132⟩ := ConvexMeasureNs1800.log_le_lem_1294 h_le_hyp_13692 H.exp_eventually_lem_18
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  obtain ⟨J⟩ := (H.abelian_heights_eq_lem_2442 top H.convex_measure_eq_lem_2594.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_step_hyp_20778 h_log_le_hyp_132
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.core_arithmetic_le_lem_1050 j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.convex_measure_eq_lem_2594.1.1 m).add ((H.convex_measure_eq_lem_2594.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := ConvexMeasureNs1800.convex_measure_le_of_measurable_zmod_lem_2 hT J hm hle hζ IsConvexMeasureExistsPred82
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg val_fld_2864.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
