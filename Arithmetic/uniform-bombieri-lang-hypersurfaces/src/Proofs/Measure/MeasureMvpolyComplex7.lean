import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core.MeasureMvpolyNs16
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def aux_sym_177 (R : aux_sym_2191 Y N) (ξ : AuxStruct22 N) (e : Y → ℂ) (w : Y) : ℝ :=
  (aux_sym_1914 (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + aux_sym_1914 (R.p w) + ‖1 - e w‖ ^ 2)

private lemma aux_sym_6697 (u : AuxStruct22 N) : 0 ≤ aux_sym_1914 u := Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_le_lem_191 (u : AuxStruct22 N) : ‖u‖ ^ 2 ≤ aux_sym_1914 u := by
  have h : ‖u‖ ≤ Real.sqrt (aux_sym_1914 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (aux_sym_6697 u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (aux_sym_6697 u)).1 h

private lemma norm_le_lem_115 (u : AuxStruct22 N) : aux_sym_1914 u ≤ N * ‖u‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma aux_le_lem_6489 (v ξ : AuxStruct22 N) : aux_sym_1914 v ≤ 2 * aux_sym_1914 (v - ξ) + 2 * aux_sym_1914 ξ := by
  unfold aux_sym_1914
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914; fun_prop

omit [TopologicalSpace Y] in
private lemma aux_lt_lem_7 (R : aux_sym_2191 Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + aux_sym_1914 (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := aux_sym_6697 (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma aux_le_lem_6781 (R : aux_sym_2191 Y N) (ξ : AuxStruct22 N) (e : Y → ℂ) (w : Y) : 0 ≤ aux_sym_177 R ξ e w := by
  unfold aux_sym_177; have := aux_sym_6697 (R.p w - ξ); have := aux_lt_lem_7 R e w; positivity

private lemma aux_le_lem_8844 {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma continuous_of_complex_lem_20 (hS : mvpolyComplexDerivDef_4) {R : aux_sym_2191 Y N} (hR : R.mvpolyEvalDef_9) (ξ : AuxStruct22 N) {e : Y → ℂ}
    (he : R.aux_sym_8435 e) : ContinuousOn (aux_sym_177 R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, h_step_52819, -, -⟩ := hS N Y R hR
  have aux_sym_7728 := h_step_52819 e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub aux_sym_7728).norm).pow 2
  refine ContinuousOn.div ((continuous_lem_26.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (continuous_lem_26.comp_continuousOn hp)).add h1) fun w _ => (aux_lt_lem_7 R e w).ne'

private lemma le_of_mvpoly_complex_lem_10 (hS : mvpolyComplexDerivDef_4) {R : aux_sym_2191 Y N} (hR : R.mvpolyEvalDef_9) {ξ : AuxStruct22 N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.aux_sym_8435 e) (aux_sym_3145 : ∀ w ∈ R.aux_sym_124 ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.aux_sym_124 ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ aux_sym_177 R ξ e w ∨ ∃ w₀ ∈ R.aux_sym_124 ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, h_step_19393, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : AuxStruct22 N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := h_step_19393 (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have h_step_28739 : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have aux_sym_398 : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.aux_sym_124 ξ := (hbij ξ h_step_28739).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds h_step_28739)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds h_step_28739] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds h_step_28739)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, h_step_48216⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 aux_sym_398)
  set δ' := min (min δ ρ) 1 with aux_sym_5513
  have h_step_9198 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := aux_sym_1914 ξ
  have hs : 0 ≤ s := aux_sym_6697 ξ
  set d := δ' ^ 2
  have hd : 0 < d := by positivity
  set M : ℝ := 1 + 2 * N + 2 * s
  have hM : 0 < M := by positivity
  set m₁ : ℝ := 1 / (2 + (1 + 2 * s) / d)
  set m₂ : ℝ := 1 / (4 * M + 1)
  have hm₁ : 0 < m₁ := by positivity
  have hm₂ : 0 < m₂ := by positivity
  refine ⟨min (min 1 m₁) m₂, lt_min (lt_min one_pos hm₁) hm₂, fun w hw => ?_⟩
  have hc1 : min (min 1 m₁) m₂ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have aux_sym_9449 : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ aux_sym_1914 (R.p w) := aux_sym_6697 _
  have ha0 : 0 ≤ aux_sym_1914 (R.p w - ξ) := aux_sym_6697 _
  have hP2 := aux_le_lem_6489 (R.p w) ξ
  by_cases h_step_54295 : δ' ≤ ‖R.p w - ξ‖
  · left
    refine aux_le_lem_8844 hc1 aux_sym_9449 hP0 ?_
    have aux_sym_5150 : d ≤ aux_sym_1914 (R.p w - ξ) :=
      (pow_le_pow_left₀ h_step_9198.le h_step_54295 2).trans (norm_le_lem_191 _)
    have h1 : 1 ≤ aux_sym_1914 (R.p w - ξ) / d := (one_le_div hd).2 aux_sym_5150
    have h_step_2030 : m₁ * (1 + 2 * aux_sym_1914 (R.p w - ξ) + 2 * s) ≤ aux_sym_1914 (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : aux_sym_1914 (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (aux_sym_1914 (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + aux_sym_1914 (R.p w)) ≤ m₁ * (1 + 2 * aux_sym_1914 (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := h_step_2030
  · rw [not_le] at h_step_54295
    have h_step_44001 : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact h_step_54295.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h_step_18087 : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact h_step_54295.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.aux_sym_124 (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ h_step_18087).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.aux_sym_124 ξ := (hbij ξ h_step_28739).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := h_step_48216 (by rwa [mem_ball] at h_step_44001) k
    rcases aux_sym_3145 _ hmem with h0 | h1
    · left
      have h_step_41736 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have aux_sym_1561 : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have h_step_42453 : ‖R.p w - ξ‖ ≤ 1 := h_step_54295.le.trans (min_le_right _ _)
      have haN : aux_sym_1914 (R.p w - ξ) ≤ N := by
        have := norm_le_lem_115 (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h_step_31127 : 1 + aux_sym_1914 (R.p w) ≤ M := by simp only [M]; linarith
      unfold aux_sym_177
      rw [le_div_iff₀ (aux_lt_lem_7 R e w)]
      have aux_sym_7610 : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have h_step_29270 : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have h_step_32989 : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + aux_sym_1914 (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul aux_sym_7610 (by linarith) (by positivity) hm₂.le
        _ ≤ aux_sym_1914 (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h_step_32989)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma eventually_nhds_le_of_complex_lem_4 (hS : mvpolyComplexDerivDef_4) {r : ℕ} {R : aux_sym_2191 Y N} (hR : R.mvpolyEvalDef_9)
    (ξ : Fin r → AuxStruct22 N) (e : Fin r → Y → ℂ) (he : ∀ j, R.aux_sym_8435 (e j))
    (hdisj : ∀ j k w, w ∈ R.aux_sym_124 (ξ j) → e j w = 1 → w ∈ R.aux_sym_124 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.aux_sym_124 (ξ j)) (h1 : e j w₀ = 1) (aux_sym_6589 : R.AuxNs4283 f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, h_step_52819, -, -⟩ := hS N Y R hR
  have h_step_11811 : w₀ ∈ R.Ω := hw₀.1
  have h_step_50679 : R.p w₀ = ξ j := hw₀.2
  obtain ⟨aux_sym_8690, h_step_31245⟩ := aux_sym_6589
  have h_step_27044 : ∀ k, k ≠ j → 0 < aux_sym_177 R (ξ k) (e k) w₀ := by
    intro k hk
    unfold aux_sym_177
    refine div_pos ?_ (aux_lt_lem_7 R (e k) w₀)
    rcases (add_nonneg (aux_sym_6697 (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : aux_sym_1914 (R.p w₀ - ξ k) = 0 := by
        have := aux_sym_6697 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := aux_sym_6697 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := norm_le_lem_191 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have h_step_44514 : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨h_step_11811, hpk⟩ h_step_44514).symm
  have h_step_4318 : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → aux_sym_177 R (ξ k) (e k) w₀ / 2 < aux_sym_177 R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (continuous_of_complex_lem_20 hS hR (ξ k) (he k)).continuousWithinAt h_step_11811
      filter_upwards [hc.eventually_const_lt (half_lt_self (h_step_27044 k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + aux_sym_1914 (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (continuous_lem_26.comp_continuousOn hp)).add
      (((continuousOn_const.sub (h_step_52819 _ (he j))).norm).pow 2)).continuousWithinAt h_step_11811
  obtain ⟨M, h_step_20107⟩ : ∃ M : ℝ, M = 1 + aux_sym_1914 (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := aux_lt_lem_7 R (e j) w₀; rw [h_step_20107]; linarith
  have h_step_23530 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + aux_sym_1914 (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [h_step_20107]; exact hden.eventually_lt_const (lt_add_one _)
  have aux_sym_4697 : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt h_step_11811).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, h_step_41183⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (aux_sym_177 R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [h_step_18648]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (h_step_27044 k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [h_step_41183]; exact Real.exp_pos _
  refine ⟨aux_sym_8690 ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [h_step_31245, h_step_4318, h_step_23530, aux_sym_4697] with w hfv hw hD h_step_35783
  rw [h_step_50679] at hfv
  obtain ⟨q, h_step_4024⟩ : ∃ q : ℝ, q = aux_sym_177 R (ξ j) (e j) w := ⟨_, rfl⟩
  have aux_sym_2439 : 0 ≤ q := h_step_4024 ▸ aux_le_lem_6781 R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ aux_sym_8690 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (aux_sym_8690 * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = aux_sym_8690 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have h_step_45902 : q * (1 + aux_sym_1914 (R.p w) + ‖1 - e j w‖ ^ 2) = aux_sym_1914 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [h_step_4024, aux_sym_177]; field_simp [(aux_lt_lem_7 R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ aux_sym_1914 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := norm_le_lem_191 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + aux_sym_1914 (R.p w) + ‖1 - e j w‖ ^ 2) := h_step_45902.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le aux_sym_2439
      _ = M * q := mul_comm _ _
  have aux_sym_8200 : q ^ μ * B ≤ ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_step_4024, h_step_18648]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (h_step_4024 ▸ aux_sym_2439) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (h_step_27044 k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (h_step_27044 k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have aux_sym_4200 : E ≤ Real.exp (L w) := by rw [h_step_41183]; exact Real.exp_le_exp.2 h_step_35783.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ :=
    mul_le_mul aux_sym_4200 aux_sym_8200 (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ aux_sym_8690 ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ aux_sym_8690 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ aux_sym_8690 ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = aux_sym_8690 ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem norm_exp_le_of_mvpoly_lem_2 (hS : mvpolyComplexDerivDef_4) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : aux_sym_2191 Y N}
    (hR : R.mvpolyEvalDef_9) (ξ : Fin r → AuxStruct22 N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.aux_sym_8435 (e j)) (aux_sym_3145 : ∀ j, ∀ w ∈ R.aux_sym_124 (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.aux_sym_124 (ξ j) → e j w = 1 → w ∈ R.aux_sym_124 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (aux_sym_6589 : ∀ j, ∀ w ∈ R.aux_sym_124 (ξ j), e j w = 1 → R.AuxNs4283 f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((aux_sym_1914 (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + aux_sym_1914 (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.aux_sym_124 (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := eventually_nhds_le_of_complex_lem_4 hS hR ξ e he hdisj hL μ hw₀ h1 (aux_sym_6589 j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ aux_sym_177 R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.aux_sym_124 (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    le_of_mvpoly_complex_lem_10 hS hR (hξ j) (he j) (aux_sym_3145 j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.aux_sym_124 (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, h_step_31612⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ)
  have h_step_3293 : 0 ≤ Real.exp (L w) * ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (aux_le_lem_6781 _ _ _ _) μ)
  by_cases aux_sym_3246 : ∀ j, c j ≤ aux_sym_177 R (ξ j) (e j) w
  · have aux_sym_8200 : cc ≤ ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (aux_sym_3246 j) μ
    have aux_sym_4200 : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left aux_sym_8200 (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left aux_sym_4200 (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, aux_sym_177 R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_3293
  · rw [not_forall] at aux_sym_3246
    obtain ⟨j, hj⟩ := aux_sym_3246
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, aux_sym_177 R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((h_step_31612 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) h_step_3293
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h_step_3293

end aux_sym_5167.aux_sym_7962.Core.MeasureMvpolyNs16
