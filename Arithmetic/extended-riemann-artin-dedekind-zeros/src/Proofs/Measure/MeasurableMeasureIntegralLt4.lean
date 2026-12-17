module

public import Proofs.Measure.MeasurableMeasureIntegralLe42
public import Proofs.Norm.ComplexNormFinset8
public import Proofs.Measure.MeasureComplexAnalyticLe2
public import Proofs.Measure.MeasureIntegralComplexLt2
public import Proofs.Measure.MeasurableMeasureIntegrableLe29
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace aux_sym_10207.AuxNs6808

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem finset_lt_lem_12 {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' aux_sym_8036
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) aux_sym_8036
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have aux_sym_2616 : |γ - 0| = |γ| := by rw [sub_zero]
    have aux_sym_9157 : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have aux_sym_3991 : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have aux_sym_2362 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl aux_sym_8036
        | (simp only [f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362]; linarith)

theorem log_le_lem_619 {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ logDef_16 u0 T := by
  unfold logDef_16
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem ennreal_finset_le_of_complex_lem (D : AuxNs208 sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.integralSumDef_2 T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (aux_sym_4336 (D.aux_sym_153 c) (fun τ => integralComplexDef_11 T (target γ ψ u0 T τ) c)).re +
          C * (logDef_16 u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.integralNormEnnrealDef T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logDef_16 u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose aux_sym_8801 hrf Mf hMf using fun (k : D.idx) (c : ℝ) => aux_le_lem_1660 D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / aux_sym_8801 k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / aux_sym_8801 k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have h_step_54353 : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with h_step_16157
  have hρ : 0 < ρ := by
    rw [h_step_16157]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with h_step_7004
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_step_37628 : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have h_step_50389 : ∀ k, ∀ c ∈ S, r ≤ aux_sym_8801 k c := by
    intro k c hc
    have h1 : 1 / aux_sym_8801 k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / aux_sym_8801 k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / aux_sym_8801 k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ aux_sym_8801 k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with h_step_40996
  have aux_sym_7333 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have h_step_53921 : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine finset_lt_lem_12 hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [h_step_16157, if_neg h]
    linarith
  obtain ⟨aux_sym_9729, h_step_53640, h_step_2179⟩ := integral_ennreal_le_lem_9 D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have aux_sym_1930 : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.normSumDef_2 with hA
  have h_step_37854 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have aux_sym_9197 : 0 ≤ A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) := by positivity
  have aux_sym_2752 : 0 ≤ K * (60 * n * aux_sym_9729) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) + 1 + K * (60 * n * aux_sym_9729), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have h_step_42436 : 0 < u0 := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  set B : ℝ := logDef_16 u0 T with h_step_32497
  have h_step_12468 : Real.log 2 ≤ B := log_le_lem_619 hu0 hT
  have h_step_10407 : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with h_step_23018
  have hFc : ∀ τ, Continuous (integralComplexDef_11 T (F τ)) := continuous_of_complex_lem_47 γ ψ h_step_42436 aux_sym_4786
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖integralComplexDef_11 T (F τ) t‖ ^ 2 with h_step_11421
  have h_step_16341 : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have aux_sym_6804 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with h_step_39327
  have h_step_43032 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (norm_card_le_of_complex_lem_10 hψ h_step_42436 aux_sym_4786 t).trans ?_
    have h1 := norm_le_lem_198 h_step_42436 aux_sym_4786 t
    have h2 := norm_le_lem_198 h_step_42436 aux_sym_4786 (t + γ)
    have h3 := norm_le_lem_198 h_step_42436 aux_sym_4786 (t - γ)
    have h_step_27707 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖complexDef_234 u0 T t‖ ^ 2 + ‖complexDef_234 u0 T (t + γ)‖ ^ 2 +
          ‖complexDef_234 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_step_39327]; ring
  have h_step_25648 : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (norm_card_le_of_complex_lem_10 hψ h_step_42436 aux_sym_4786 t).trans ?_
    have e1 := norm_le_lem_162 h_step_42436 aux_sym_4786 hr0 hr1 h0.le
    have e2 := norm_le_lem_162 h_step_42436 aux_sym_4786 hr0 hr1 h1.le
    have aux_sym_7858 := norm_le_lem_162 h_step_42436 aux_sym_4786 hr0 hr1 h2.le
    have h_step_27707 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖complexDef_234 u0 T t‖ ^ 2 + ‖complexDef_234 u0 T (t + γ)‖ ^ 2 +
          ‖complexDef_234 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [h_step_39327]; ring
  have aux_sym_4348 : Measurable fun t : ℝ => ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2) :=
    ((continuous_lem_167 h_step_42436 aux_sym_4786).norm.pow 2).measurable.ennreal_ofReal
  have h_step_39293 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have h_step_34776 : ∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2)) γ
    have h_step_4632 : ∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2)) γ
    have h_step_2926 := integral_norm_le_lem_3 h_step_42436 aux_sym_4786
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2) + ENNReal.ofReal (‖complexDef_234 u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖complexDef_234 u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_card_le_of_complex_lem_10 hψ h_step_42436 aux_sym_4786 t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖complexDef_234 u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖complexDef_234 u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖complexDef_234 u0 T (t + γ)‖ ^ 2))
              (aux_sym_4348.add (aux_sym_4348.comp (measurable_id.add_const γ))),
            lintegral_add_left aux_sym_4348]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [h_step_34776, h_step_4632]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have h_step_10280 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_39293
  have h_step_31419 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.aux_sym_257 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (h_step_43032 t) (abs_nonneg (D.aux_sym_257 k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal aux_sym_9729 := by
          gcongr
          exact h_step_2179 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have h_step_46954 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.aux_sym_257 k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * aux_sym_9729) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.aux_sym_257 k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.aux_sym_257 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (h_step_25648 t ht) (abs_nonneg (D.aux_sym_257 k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.aux_sym_257 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal aux_sym_9729 := by
          gcongr
          exact h_step_2179 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.aux_sym_71 T k F F t).re with h_step_34025
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (continuous_lem_76 D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with h_step_11530
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with h_step_16739
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (integral_tendsto_of_continuous_lem_2 (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have aux_sym_398 := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at aux_sym_398
    obtain ⟨ε, hε, h_step_20657⟩ := aux_sym_398
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ aux_sym_6035 => ?_⟩
    have hδr : δ ≤ r := aux_sym_6035.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have h_step_25730 : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := h_step_20657 h_step_25730 hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * aux_sym_9729 with h_step_50942
    have hk : ∀ k, ∫ t, D.aux_sym_257 k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have h_step_5159 : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (integral_ennreal_le_of_continuous_lem (S := S) (m := m k) hr0 hδ hδr aux_sym_7333 h_step_5159 hsep
        (continuous_lem_202 D k hδ) (hqc k) h_step_16341 aux_sym_6804 (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_step_31419 k δ hδ hδ1)) h_step_10280).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (norm_sum_le_lem_5 D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (h_step_50389 k c hc)) (hs.trans (h_step_50389 k c hc))).trans
          (h_step_53921 k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) h_step_39293
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (h_step_46954 k δ hδ hδ1)
        gcongr
        rw [h_step_50942]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (aux_sym_4336 (D.aux_sym_153 c) (fun τ => integralComplexDef_11 T (F τ) c)).re := by
      rw [h_step_16739, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← sum_lem_108 D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [h_step_11530, h_step_34025, add_zero]
      ring
    have hsum : D.integralSumDef_2 T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.integralSumDef_2 T δ F = ∑ k, ∫ t, D.aux_sym_257 k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * aux_sym_9729 / r ^ 2) := by
      rw [h_step_50942]
      ring
    have f1 : 0 ≤ A * (24 * n * aux_sym_9729 / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have aux_sym_2616 : 0 ≤ K * (60 * n * aux_sym_9729) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have aux_sym_5852 : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [h_step_10407]
    have h_step_33321 : D.integralNormEnnrealDef T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729) := by
      unfold AuxNs208.integralNormEnnrealDef
      exact Finset.sum_le_sum fun k _ => h_step_31419 k δ hδ hδ1
    have h_step_40890 : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [aux_sym_9197]) (sq_nonneg B)
    have g2 : 0 ≤ n * aux_sym_9729 := mul_nonneg aux_sym_1930 h_step_53640
    have aux_sym_8244 : 3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729 ≤ 60 * n * aux_sym_9729 * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729 = (n * aux_sym_9729) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * aux_sym_9729 * B ^ 2 = (n * aux_sym_9729) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [aux_sym_5852]) g2
    have aux_sym_10718 := mul_le_mul_of_nonneg_left aux_sym_8244 hK0
    have e : (A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) + 1 + K * (60 * n * aux_sym_9729)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) + 1) * B ^ 2 + K * (60 * n * aux_sym_9729 * B ^ 2) := by
      ring
    have aux_sym_1654 : K * (3 * n * (2 * (B ^ 2 + 4)) * aux_sym_9729) ≤
        (A * (72 * n * M + 24 * n * aux_sym_9729 / r ^ 2) + 1 + K * (60 * n * aux_sym_9729)) * B ^ 2 := by
      rw [e]
      linarith only [g1, aux_sym_10718]
    exact (h_step_33321.trans_eq h_step_40890).trans (ENNReal.ofReal_le_ofReal aux_sym_1654)

end aux_sym_10207.AuxNs6808
