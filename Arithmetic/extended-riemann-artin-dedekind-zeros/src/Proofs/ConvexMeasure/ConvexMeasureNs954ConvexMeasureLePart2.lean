module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem convex_measure_le_of_zmod_lem_74 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p} {h_step_hyp_53990 : ZmodLogZmodStruct w sc q' ((1 - lam) • g')} {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)}
    (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660) (h_step_hyp_9892 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_53990) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg val_fld_2864.le _
  have h_log_height_hyp_12 : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.exp_eventually_lem_18]
  set Q : ℕ := ⌈Real.exp x⌉₊ with h_step_hyp_55996
  have h_lt_hyp_742 : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨h_lt_hyp_742.ne'⟩
  have h_step_hyp_9322 : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have h_le_hyp_5894 : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have h_step_hyp_20778 : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) h_step_hyp_9322
  have h_log_le_hyp_132 : Real.log Q ≤ s := by
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast h_lt_hyp_742
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log h_ne_zero_hyp_604 h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.abelian_heights_eq_lem_2442 top H.convex_measure_eq_lem_2594.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h] at h1
    simp at h1
  have hw := sc.computable_exists_lem_38 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_step_hyp_9926 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      sumIntegralDef sc.n b b ≤ s := by
    intro b artin_galois_exists_lem_376 hbt
    calc sumIntegralDef sc.n b b ≤ sc.n * Real.log sc.Y :=
          log_le_of_measurable_lem_4 artin_galois_exists_lem_376 (fun m μ => (hbt m μ).trans (J.le_one m μ)) h_le_hyp_11368 fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := h_step_hyp_9926 p H.convex_measure_eq_lem_2594.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := h_step_hyp_9926 ((1 - lam) • g') (fun m => (H.convex_measure_eq_lem_2594.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := h_step_hyp_9926 ((1 - lam) • g) (fun m => (H.convex_measure_eq_lem_2594.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : ZmodLogZmodStruct w sc q₀ b), ConvexMeasureNs1482.AbsZmodStruct2 ζ →
      sumIntegralDef sc.n b b ≤ s → ∀ X : towerBound → ZMod q₀, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.finrank_abs_zmod_eq_lem X hX)).2
    have h_step_hyp_53286 : 1 / sc.T ≤ 1 := (div_le_one val_fld_2864).2 val_fld_5822
    have hs1 : 1 ≤ s := Real.one_le_rpow val_fld_5822 (by norm_num)
    have hn := convex_measure_eq_zero_lem_728 (ζ.Y X)
    nlinarith
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E := Z) (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) (E' := X') h_eq_hyp_4346
  have h_log_le_hyp_586 : Real.log q' ≤ s := by
    have h_le_hyp_7746 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log h_le_hyp_7746 h1).trans (H.polynomialRingsDef_220.trans hxs)
  have hF : norm_integral_eq_of_measurable_lem (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ s := by
    rw [convex_measure_eq_lem_6884]
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ≤ √s := AnalyticZeroFree.core_arithmetic_le_of_log_zmod_lem_4 w.A.toConvexMeasureNs210 hX' id h_log_le_hyp_586
    have hs1 : 1 ≤ s := Real.one_le_rpow val_fld_5822 (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.exp_le_lem_62
    have h5 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
    have core_arithmetic_eq_lem_23628 := lam.2
    nlinarith
  have hp := hcell h_step_hyp_56660 h_step_hyp_40630 hgp Z IsConvexMeasureExistsPred82
  have hf := hcell h_step_hyp_53990 h_step_hyp_9892 hgf X' hX'
  have hh := hcell h_step_hyp_46960 h_step_hyp_2022 hgh Z IsConvexMeasureExistsPred82
  have hA := AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 (h_step_hyp_56660.Y Z) (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
  have hB := AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 (h_step_hyp_53990.Y X') (h_step_hyp_46960.Y Z)
  have hd := AnalyticZeroFree.convex_measure_le_lem_2196 (h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have h_le_hyp_3688 : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have matrix_linear_eq_lem_9940 : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [matrix_linear_eq_lem_9940]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg val_fld_2864.le _
    rw [hsplit]
    nlinarith
  linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
