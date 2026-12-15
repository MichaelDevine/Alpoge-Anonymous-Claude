module

public import Proofs.ConvexMeasure.ConvexMeasureNs2208NormLe1146
public import Proofs.CombinatoricsGraph.ConvexMeasureNs2208Sum264
public import Proofs.ComplexAnalytic.ConvexMeasureNs2208AnalyticOrderAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs2208ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs2208IntegralContAbs
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs2208

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem abs_ne_lem_50 {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' coeff_ne_zero_of_val_lem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) coeff_ne_zero_of_val_lem
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have linear_recurrence_eq_lem_228 : |γ - 0| = |γ| := by rw [sub_zero]
    have linear_recurrence_eq_lem_836 : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have linear_recurrence_eq_lem_360 : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have linear_recurrence_iff_lem_14 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl coeff_ne_zero_of_val_lem
        | (simp only [f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14]; linarith)

theorem log_le_lem_1146 {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ logDef_12 u0 T := by
  unfold logDef_12
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem sum_exists_of_norm_lem (D : ConvexMeasureNs50 sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.sumIntegralDef_8 T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (sumDef_264 (D.matrixLinearDef_20 c) (fun τ => integralDef_42 T (target γ ψ u0 T τ) c)).re +
          C * (logDef_12 u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.normAbsSumDef T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logDef_12 u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose norm_le_lem_972 hrf Mf hMf using fun (k : D.idx) (c : ℝ) => analytic_order_abs_le_lem D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / norm_le_lem_972 k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / norm_le_lem_972 k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have h_step_hyp_61424 : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with h_step_hyp_18288
  have hρ : 0 < ρ := by
    rw [h_step_hyp_18288]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with h_step_hyp_7974
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_exp_norm_lt_hyp : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have h_le_hyp_13926 : ∀ k, ∀ c ∈ S, r ≤ norm_le_lem_972 k c := by
    intro k c hc
    have h1 : 1 / norm_le_lem_972 k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / norm_le_lem_972 k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / norm_le_lem_972 k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ norm_le_lem_972 k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with h_step_hyp_46418
  have prop_fld_1538 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have h_le_hyp_14856 : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine abs_ne_lem_50 hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [h_step_hyp_18288, if_neg h]
    linarith
  obtain ⟨CoreArithmeticNs3552, h_step_hyp_60596, h_le_hyp_604⟩ := abs_le_of_integral_lem_2 D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.normSumDef_6 with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have val_fld_5610 : 0 ≤ A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) := by positivity
  have val_fld_1540 : 0 ≤ K * (60 * n * CoreArithmeticNs3552) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) + 1 + K * (60 * n * CoreArithmeticNs3552), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have h_ne_zero_hyp_1544 : 0 < u0 := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  set B : ℝ := logDef_12 u0 T with h_step_hyp_36818
  have h_coeff_nat_deg_eq_hyp_2 : Real.log 2 ≤ B := log_le_lem_1146 hu0 hT
  have h_step_hyp_11814 : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with h_step_hyp_26032
  have hFc : ∀ τ, Continuous (integralDef_42 T (F τ)) := cont_prop_lem_98 γ ψ h_ne_zero_hyp_1544 val_fld_2864
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖integralDef_42 T (F τ) t‖ ^ 2 with h_step_hyp_12946
  have h_le_hyp_4490 : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have val_fld_4070 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with h_step_hyp_44526
  have h_ne_zero_hyp_1574 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (card_norm_le_of_sum_lem_2 hψ h_ne_zero_hyp_1544 val_fld_2864 t).trans ?_
    have h1 := norm_le_lem_812 h_ne_zero_hyp_1544 val_fld_2864 t
    have h2 := norm_le_lem_812 h_ne_zero_hyp_1544 val_fld_2864 (t + γ)
    have h3 := norm_le_lem_812 h_ne_zero_hyp_1544 val_fld_2864 (t - γ)
    have h_step_hyp_31410 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖normDef_8 u0 T t‖ ^ 2 + ‖normDef_8 u0 T (t + γ)‖ ^ 2 +
          ‖normDef_8 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_step_hyp_44526]; ring
  have h_step_hyp_29016 : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (card_norm_le_of_sum_lem_2 hψ h_ne_zero_hyp_1544 val_fld_2864 t).trans ?_
    have e1 := norm_le_of_abs_lem_28 h_ne_zero_hyp_1544 val_fld_2864 hr0 hr1 h0.le
    have e2 := norm_le_of_abs_lem_28 h_ne_zero_hyp_1544 val_fld_2864 hr0 hr1 h1.le
    have matrix_linear_eq_lem_9940 := norm_le_of_abs_lem_28 h_ne_zero_hyp_1544 val_fld_2864 hr0 hr1 h2.le
    have h_step_hyp_31410 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖normDef_8 u0 T t‖ ^ 2 + ‖normDef_8 u0 T (t + γ)‖ ^ 2 +
          ‖normDef_8 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_step_hyp_44526]; ring
  have artin_galois_exists_lem_376 : Measurable fun t : ℝ => ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2) :=
    ((cont_prop_lem_68 h_ne_zero_hyp_1544 val_fld_2864).norm.pow 2).measurable.ennreal_ofReal
  have h_step_hyp_44490 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have h_integral_hyp_34 : ∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2)) γ
    have h_integral_hyp_6 : ∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2)) γ
    have h_eq_hyp_462 := norm_le_of_integral_lem_4 h_ne_zero_hyp_1544 val_fld_2864
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2) + ENNReal.ofReal (‖normDef_8 u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖normDef_8 u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (card_norm_le_of_sum_lem_2 hψ h_ne_zero_hyp_1544 val_fld_2864 t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖normDef_8 u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖normDef_8 u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖normDef_8 u0 T (t + γ)‖ ^ 2))
              (artin_galois_exists_lem_376.add (artin_galois_exists_lem_376.comp (measurable_id.add_const γ))),
            lintegral_add_left artin_galois_exists_lem_376]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [h_integral_hyp_34, h_integral_hyp_6]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have h_step_hyp_11682 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_hyp_44490
  have h_le_hyp_8788 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (h_ne_zero_hyp_1574 t) (abs_nonneg (D.mvpolyPolyIdealDef k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal CoreArithmeticNs3552 := by
          gcongr
          exact h_le_hyp_604 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have h_integral_le_hyp_12 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * CoreArithmeticNs3552) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (h_step_hyp_29016 t ht) (abs_nonneg (D.mvpolyPolyIdealDef k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.mvpolyPolyIdealDef k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal CoreArithmeticNs3552 := by
          gcongr
          exact h_le_hyp_604 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.derivDef_2 T k F F t).re with h_step_hyp_38540
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (cont_prop_of_integrable_lem_4 D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with h_eq_hyp_2040
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with h_step_hyp_18942
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (tendsto_integral_eq_of_cont_lem (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨ε, hε, h_step_hyp_23330⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ prop_fld_1244 => ?_⟩
    have hδr : δ ≤ r := prop_fld_1244.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have h_le_hyp_7184 : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := h_step_hyp_23330 h_le_hyp_7184 hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * CoreArithmeticNs3552 with h_step_hyp_57566
    have hk : ∀ k, ∫ t, D.mvpolyPolyIdealDef k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have h_step_hyp_5882 : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (integral_prop_of_cont_abs_lem (S := S) (m := m k) hr0 hδ hδr prop_fld_1538 h_step_hyp_5882 hsep
        (cont_prop_lem_94 D k hδ) (hqc k) h_le_hyp_4490 val_fld_4070 (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_le_hyp_8788 k δ hδ hδ1)) h_step_hyp_11682).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (norm_sum_le_lem_26 D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (h_le_hyp_13926 k c hc)) (hs.trans (h_le_hyp_13926 k c hc))).trans
          (h_le_hyp_14856 k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) h_step_hyp_44490
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h_integral_le_hyp_12 k δ hδ hδ1)
        gcongr
        rw [h_step_hyp_57566]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (sumDef_264 (D.matrixLinearDef_20 c) (fun τ => integralDef_42 T (F τ) c)).re := by
      rw [h_step_hyp_18942, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← analytic_order_sum_eq_lem D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [h_eq_hyp_2040, h_step_hyp_38540, add_zero]
      ring
    have hsum : D.sumIntegralDef_8 T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.sumIntegralDef_8 T δ F = ∑ k, ∫ t, D.mvpolyPolyIdealDef k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * CoreArithmeticNs3552 / r ^ 2) := by
      rw [h_step_hyp_57566]
      ring
    have f1 : 0 ≤ A * (24 * n * CoreArithmeticNs3552 / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have linear_recurrence_eq_lem_228 : 0 ≤ K * (60 * n * CoreArithmeticNs3552) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have val_fld_3474 : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [h_step_hyp_11814]
    have h_step_hyp_37732 : D.normAbsSumDef T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552) := by
      unfold ConvexMeasureNs50.normAbsSumDef
      exact Finset.sum_le_sum fun k _ => h_le_hyp_8788 k δ hδ hδ1
    have h_card_hyp_132 : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [val_fld_5610]) (sq_nonneg B)
    have g2 : 0 ≤ n * CoreArithmeticNs3552 := mul_nonneg core_arithmetic_le_lem_1142 h_step_hyp_60596
    have coreArithmeticDef_2204 : 3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552 ≤ 60 * n * CoreArithmeticNs3552 * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552 = (n * CoreArithmeticNs3552) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * CoreArithmeticNs3552 * B ^ 2 = (n * CoreArithmeticNs3552) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [val_fld_3474]) g2
    have artin_galois_eq_lem_10278 := mul_le_mul_of_nonneg_left coreArithmeticDef_2204 hK0
    have e : (A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) + 1 + K * (60 * n * CoreArithmeticNs3552)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) + 1) * B ^ 2 + K * (60 * n * CoreArithmeticNs3552 * B ^ 2) := by
      ring
    have artin_galois_eq_lem_1364 : K * (3 * n * (2 * (B ^ 2 + 4)) * CoreArithmeticNs3552) ≤
        (A * (72 * n * M + 24 * n * CoreArithmeticNs3552 / r ^ 2) + 1 + K * (60 * n * CoreArithmeticNs3552)) * B ^ 2 := by
      rw [e]
      linarith only [g1, artin_galois_eq_lem_10278]
    exact (h_step_hyp_37732.trans_eq h_card_hyp_132).trans (ENNReal.ofReal_le_ofReal artin_galois_eq_lem_1364)

end ArtinDedekindLSeries.ConvexMeasureNs2208
