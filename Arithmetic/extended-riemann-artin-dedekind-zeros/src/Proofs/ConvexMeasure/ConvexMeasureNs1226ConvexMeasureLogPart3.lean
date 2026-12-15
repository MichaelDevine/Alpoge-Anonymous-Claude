module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem convex_measure_prop_of_log_zmod_lem_20 (h_le_hyp_10488 : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q (fun m μ => min (a m μ) θ)) (h_step_hyp_7182 : w.ConvexMeasureNs1206 sc Q (fun m μ => a m μ - θ))
    {h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)} {h_step_hyp_50368 : ZmodLogZmodStruct w sc q' (fun m μ => a m μ - θ)} (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_50368.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_9926 : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.ConvexMeasureNs1206 sc Q₀ b → sumIntegralDef sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h] at h1
      simp at h1
    have hw := sc.computable_exists_lem_38 P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc sumIntegralDef sc.n b b ≤ sc.n * Real.log sc.Y :=
          log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ZmodLogZmodStruct w sc q₀ b), AbsZmodStruct2 ζ →
      sumIntegralDef sc.n b b ≤ s → ∀ X : towerBound → ZMod q₀, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.finrank_abs_zmod_eq_lem X hX)).2
    have h_step_hyp_53286 : 1 / sc.T ≤ 1 := (div_le_one val_fld_2864).2 val_fld_5822
    have hn := convex_measure_eq_zero_lem_728 (ζ.Y X)
    nlinarith
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E := Z) (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) (E' := X') h_eq_hyp_4346
  have h_log_le_hyp_586 : Real.log q' ≤ s := by
    have h_le_hyp_7746 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log h_le_hyp_7746 h1).trans h_step_hyp_55370
  have hF : norm_integral_eq_of_measurable_lem (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ s := by
    rw [convex_measure_eq_lem_6884]
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ √s :=
      AnalyticZeroFree.core_arithmetic_le_of_log_zmod_lem_4 w.A.toConvexMeasureNs210 hX' id h_log_le_hyp_586
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_10488
    have h5 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
    have core_arithmetic_eq_lem_23628 := θ.2
    nlinarith
  have hm := hcell h_step_hyp_55514 h_step_hyp_7920 (h_step_hyp_9926 h_step_hyp_1282) Z IsConvexMeasureExistsPred82
  have hr := hcell h_step_hyp_50368 h_step_hyp_28466 (h_step_hyp_9926 h_step_hyp_7182) X' hX'
  have prod_prop_lem := AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 (h_step_hyp_55514.Y Z) (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
  have hd := AnalyticZeroFree.convex_measure_le_lem_2196 (h_step_hyp_55514.Y Z ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_50368.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add val_fld_2864]
      norm_num
    have h_step_hyp_48100 : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h_le_hyp_3688 : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have matrix_linear_eq_lem_9940 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [matrix_linear_eq_lem_9940]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226
