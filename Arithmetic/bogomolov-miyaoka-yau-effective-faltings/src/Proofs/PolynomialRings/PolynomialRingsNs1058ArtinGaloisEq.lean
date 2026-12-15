import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core.PolynomialRingsNs1058
open Hyperbolic (Space2 matrixNormSumDef)

variable {N : ℕ} {Y : Type} [TopologicalSpace Y]

private def artin_galois_eq_lem_56 (R : MatrixLinearNs626 Y N) (ξ : Space2 N) (e : Y → ℂ) (w : Y) : ℝ :=
  (matrixNormSumDef (R.p w - ξ) + ‖1 - e w‖ ^ 2) / (1 + matrixNormSumDef (R.p w) + ‖1 - e w‖ ^ 2)

private lemma polynomial_rings_le_lem_1180 (u : Space2 N) : 0 ≤ matrixNormSumDef u := Finset.sum_nonneg fun _ _ => by positivity

private lemma sqrt_norm_le_lem_6 (u : Space2 N) : ‖u‖ ^ 2 ≤ matrixNormSumDef u := by
  have h : ‖u‖ ≤ Real.sqrt (matrixNormSumDef u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine (Real.le_sqrt (norm_nonneg _) (polynomial_rings_le_lem_1180 u)).2 ?_
    exact Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (polynomial_rings_le_lem_1180 u)).1 h

private lemma norm_sum_le_lem_70 (u : Space2 N) : matrixNormSumDef u ≤ N * ‖u‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma norm_le_lem_734 (v ξ : Space2 N) : matrixNormSumDef v ≤ 2 * matrixNormSumDef (v - ξ) + 2 * matrixNormSumDef ξ := by
  unfold matrixNormSumDef
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖v i‖ ≤ ‖(v - ξ) i‖ + ‖ξ i‖ := by
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (v i) (ξ i)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖(v - ξ) i‖ - ‖ξ i‖)]

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef; fun_prop

omit [TopologicalSpace Y] in
private lemma norm_lt_lem (R : MatrixLinearNs626 Y N) (e : Y → ℂ) (w : Y) : 0 < 1 + matrixNormSumDef (R.p w) + ‖1 - e w‖ ^ 2 := by
  have := polynomial_rings_le_lem_1180 (R.p w); positivity

omit [TopologicalSpace Y] in
private lemma mvpoly_poly_iff_lem_110 (R : MatrixLinearNs626 Y N) (ξ : Space2 N) (e : Y → ℂ) (w : Y) : 0 ≤ artin_galois_eq_lem_56 R ξ e w := by
  unfold artin_galois_eq_lem_56; have := polynomial_rings_le_lem_1180 (R.p w - ξ); have := norm_lt_lem R e w; positivity

private lemma polynomial_rings_le_lem_1624 {m a t P : ℝ} (hm : m ≤ 1) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : m * (1 + P) ≤ a) :
    m ≤ (a + t) / (1 + P + t) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

private lemma cont_prop_lem_28 (hS : IsMvpolyPolyDerivNeZeroPred) {R : MatrixLinearNs626 Y N} (hR : R.IsMvpolyPolyAbsNeZeroPred2) (ξ : Space2 N) {e : Y → ℂ}
    (he : R.ComplexAnalyticNs154 e) : ContinuousOn (artin_galois_eq_lem_56 R ξ e) R.Ω := by
  obtain ⟨hp, -, -, -, -, h_step_hyp_59684, -, -⟩ := hS N Y R hR
  have artin_galois_eq_lem_7246 := h_step_hyp_59684 e he
  have h1 : ContinuousOn (fun w => ‖1 - e w‖ ^ 2) R.Ω := ((continuousOn_const.sub artin_galois_eq_lem_7246).norm).pow 2
  refine ContinuousOn.div ((cont_eq_lem_56.comp_continuousOn (hp.sub continuousOn_const)).add h1)
    ((continuousOn_const.add (cont_eq_lem_56.comp_continuousOn hp)).add h1) fun w _ => (norm_lt_lem R e w).ne'

private lemma polynomial_rings_exists_of_mvpoly_poly_lem_102 (hS : IsMvpolyPolyDerivNeZeroPred) {R : MatrixLinearNs626 Y N} (hR : R.IsMvpolyPolyAbsNeZeroPred2) {ξ : Space2 N}
    {e : Y → ℂ} (hξ : MvPolynomial.eval ξ R.Δ ≠ 0) (he : R.ComplexAnalyticNs154 e) (matrix_linear_le_lem_662 : ∀ w ∈ R.abs_le_lem_6 ξ, e w = 0 ∨ e w = 1)
    (V : Y → Set Y) (hV : ∀ w ∈ R.abs_le_lem_6 ξ, e w = 1 → V w ∈ 𝓝[R.Ω] w) :
    ∃ c > 0, ∀ w ∈ R.Ω, c ≤ artin_galois_eq_lem_56 R ξ e w ∨ ∃ w₀ ∈ R.abs_le_lem_6 ξ, e w₀ = 1 ∧ w ∈ V w₀ := by
  obtain ⟨-, -, h_step_hyp_21932, -, -, -, -, -⟩ := hS N Y R hR
  have hopen : IsOpen {ζ : Space2 N | MvPolynomial.eval ζ R.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
  obtain ⟨σ, hσ, hbij⟩ := h_step_hyp_21932 (ball ξ ρ) isOpen_ball (convex_ball ξ ρ) fun ζ hζ => hball hζ
  have h_mem_hyp_2202 : ξ ∈ ball ξ ρ := mem_ball_self hρ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ k, ∀ᶠ ζ in 𝓝 ξ,
      (e (σ k ξ) = 1 → σ k ζ ∈ V (σ k ξ)) ∧ (e (σ k ξ) = 0 → ‖e (σ k ζ)‖ < 1 / 2) := by
    intro k
    have hmem : σ k ξ ∈ R.abs_le_lem_6 ξ := (hbij ξ h_mem_hyp_2202).mapsTo (mem_univ k)
    obtain ⟨-, hcont, hmaps⟩ := hσ k
    have hca : ContinuousAt (σ k) ξ := hcont.continuousAt (isOpen_ball.mem_nhds h_mem_hyp_2202)
    refine Filter.Eventually.and ?_ ?_
    · by_cases h1 : e (σ k ξ) = 1
      · have ht : Tendsto (σ k) (𝓝 ξ) (𝓝[R.Ω] (σ k ξ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hca, ?_⟩
          filter_upwards [isOpen_ball.mem_nhds h_mem_hyp_2202] with ζ hζ using (hmaps ζ hζ).1
        filter_upwards [ht (hV _ hmem h1)] with ζ hζ using fun _ => hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h1
    · by_cases h0 : e (σ k ξ) = 0
      · have hd : ContinuousAt (e ∘ σ k) ξ :=
          (he _ _ (hσ k)).continuousOn.continuousAt (isOpen_ball.mem_nhds h_mem_hyp_2202)
        have ht : Tendsto (e ∘ σ k) (𝓝 ξ) (𝓝 0) := by
          have := hd.tendsto; rwa [Function.comp_apply, h0] at this
        filter_upwards [ht (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with ζ hζ
        intro _; simpa using hζ
      · exact Filter.Eventually.of_forall fun ζ h => absurd h h0
  obtain ⟨δ, hδ, h_step_hyp_54446⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 matrix_linear_eq_of_mvpoly_poly_lem_12)
  set δ' := min (min δ ρ) 1 with prop_fld_1140
  have h_lt_hyp_370 : 0 < δ' := lt_min (lt_min hδ hρ) one_pos
  set s := matrixNormSumDef ξ
  have hs : 0 ≤ s := polynomial_rings_le_lem_1180 ξ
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
  have matrix_linear_exists_lem_1318 : 0 ≤ ‖1 - e w‖ ^ 2 := by positivity
  have hP0 : 0 ≤ matrixNormSumDef (R.p w) := polynomial_rings_le_lem_1180 _
  have ha0 : 0 ≤ matrixNormSumDef (R.p w - ξ) := polynomial_rings_le_lem_1180 _
  have hP2 := norm_le_lem_734 (R.p w) ξ
  by_cases h_norm_le_hyp_172 : δ' ≤ ‖R.p w - ξ‖
  · left
    refine polynomial_rings_le_lem_1624 hc1 matrix_linear_exists_lem_1318 hP0 ?_
    have matrix_det_le_of_cont_lem : d ≤ matrixNormSumDef (R.p w - ξ) :=
      (pow_le_pow_left₀ h_lt_hyp_370.le h_norm_le_hyp_172 2).trans (sqrt_norm_le_lem_6 _)
    have h1 : 1 ≤ matrixNormSumDef (R.p w - ξ) / d := (one_le_div hd).2 matrix_det_le_of_cont_lem
    have h_eq_hyp_322 : m₁ * (1 + 2 * matrixNormSumDef (R.p w - ξ) + 2 * s) ≤ matrixNormSumDef (R.p w - ξ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : matrixNormSumDef (R.p w - ξ) * ((1 + 2 * s) / d) = (1 + 2 * s) * (matrixNormSumDef (R.p w - ξ) / d) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 + 2 * s)]
    calc min (min 1 m₁) m₂ * (1 + matrixNormSumDef (R.p w)) ≤ m₁ * (1 + 2 * matrixNormSumDef (R.p w - ξ) + 2 * s) := by
          apply mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (by linarith) (by positivity) hm₁.le
      _ ≤ _ := h_eq_hyp_322
  · rw [not_le] at h_norm_le_hyp_172
    have h_step_hyp_49698 : R.p w ∈ ball ξ δ := by
      rw [mem_ball, dist_eq_norm]; exact h_norm_le_hyp_172.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h_ideal_mem_hyp_32 : R.p w ∈ ball ξ ρ := by
      rw [mem_ball, dist_eq_norm]; exact h_norm_le_hyp_172.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hwf : w ∈ R.abs_le_lem_6 (R.p w) := ⟨hw, Set.mem_singleton _⟩
    obtain ⟨k, -, hk⟩ := (hbij _ h_ideal_mem_hyp_32).surjOn hwf
    have hk' : σ k (R.p w) = w := hk
    have hmem : σ k ξ ∈ R.abs_le_lem_6 ξ := (hbij ξ h_mem_hyp_2202).mapsTo (mem_univ k)
    obtain ⟨hA, hB⟩ := h_step_hyp_54446 (by rwa [mem_ball] at h_step_hyp_49698) k
    rcases matrix_linear_le_lem_662 _ hmem with h0 | h1
    · left
      have h_step_hyp_47216 : ‖e w‖ < 1 / 2 := by rw [← hk']; exact hB h0
      have IsSumExistsPred28 : 1 / 2 ≤ ‖1 - e w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (e w); simp at this; linarith
      have ht : 1 / 4 ≤ ‖1 - e w‖ ^ 2 := by nlinarith
      have h_step_hyp_47996 : ‖R.p w - ξ‖ ≤ 1 := h_norm_le_hyp_172.le.trans (min_le_right _ _)
      have haN : matrixNormSumDef (R.p w - ξ) ≤ N := by
        have := norm_sum_le_lem_70 (R.p w - ξ)
        have : ‖R.p w - ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R.p w - ξ)]
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have h_eq_hyp_5400 : 1 + matrixNormSumDef (R.p w) ≤ M := by simp only [M]; linarith
      unfold artin_galois_eq_lem_56
      rw [le_div_iff₀ (norm_lt_lem R e w)]
      have abs_eq_lem_1044 : min (min 1 m₁) m₂ ≤ m₂ := min_le_right _ _
      have h_le_hyp_8154 : m₂ * (4 * M + 1) = 1 := by simp only [m₂]; field_simp
      have h_le_hyp_9250 : m₂ ≤ 1 := by
        rw [show m₂ = 1 / (4 * M + 1) from rfl, div_le_one (by positivity)]; linarith
      calc min (min 1 m₁) m₂ * (1 + matrixNormSumDef (R.p w) + ‖1 - e w‖ ^ 2)
          ≤ m₂ * (M + ‖1 - e w‖ ^ 2) := by
            apply mul_le_mul abs_eq_lem_1044 (by linarith) (by positivity) hm₂.le
        _ ≤ matrixNormSumDef (R.p w - ξ) + ‖1 - e w‖ ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h_le_hyp_9250)]
    · right
      exact ⟨σ k ξ, hmem, h1, hk' ▸ hA h1⟩

private lemma exp_norm_eventually_of_cont_lem (hS : IsMvpolyPolyDerivNeZeroPred) {r : ℕ} {R : MatrixLinearNs626 Y N} (hR : R.IsMvpolyPolyAbsNeZeroPred2)
    (ξ : Fin r → Space2 N) (e : Fin r → Y → ℂ) (he : ∀ j, R.ComplexAnalyticNs154 (e j))
    (hdisj : ∀ j k w, w ∈ R.abs_le_lem_6 (ξ j) → e j w = 1 → w ∈ R.abs_le_lem_6 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} (μ : ℕ) {j : Fin r} {w₀ : Y}
    (hw₀ : w₀ ∈ R.abs_le_lem_6 (ξ j)) (h1 : e j w₀ = 1) (core_arithmetic_eq_lem_15176 : R.VanishesAt f w₀ μ) :
    ∃ K : ℝ, ∀ᶠ w in 𝓝[R.Ω] w₀, ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ) := by
  classical
  obtain ⟨hp, -, -, -, -, h_step_hyp_59684, -, -⟩ := hS N Y R hR
  have h_mem_hyp_958 : w₀ ∈ R.Ω := hw₀.1
  have h_step_hyp_57262 : R.p w₀ = ξ j := hw₀.2
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_35444⟩ := core_arithmetic_eq_lem_15176
  have h_mem_hyp_2086 : ∀ k, k ≠ j → 0 < artin_galois_eq_lem_56 R (ξ k) (e k) w₀ := by
    intro k hk
    unfold artin_galois_eq_lem_56
    refine div_pos ?_ (norm_lt_lem R (e k) w₀)
    rcases (add_nonneg (polynomial_rings_le_lem_1180 (R.p w₀ - ξ k)) (sq_nonneg ‖1 - e k w₀‖)).lt_or_eq with h | h
    · exact h
    · exfalso
      have ha : matrixNormSumDef (R.p w₀ - ξ k) = 0 := by
        have := polynomial_rings_le_lem_1180 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have ht : ‖1 - e k w₀‖ ^ 2 = 0 := by
        have := polynomial_rings_le_lem_1180 (R.p w₀ - ξ k); have := sq_nonneg ‖1 - e k w₀‖; linarith
      have hpk : R.p w₀ = ξ k := by
        have := sqrt_norm_le_lem_6 (R.p w₀ - ξ k)
        rw [ha] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (R.p w₀ - ξ k)]))
      have h_le_hyp_12408 : e k w₀ = 1 := by
        have : ‖1 - e k w₀‖ = 0 := by simpa using ht
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      exact hk (hdisj j k w₀ hw₀ h1 ⟨h_mem_hyp_958, hpk⟩ h_le_hyp_12408).symm
  have h_step_hyp_4914 : ∀ᶠ w in 𝓝[R.Ω] w₀, ∀ k, k ≠ j → artin_galois_eq_lem_56 R (ξ k) (e k) w₀ / 2 < artin_galois_eq_lem_56 R (ξ k) (e k) w := by
    refine Filter.eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Filter.Eventually.of_forall fun w h => absurd hk h
    · have hc := (cont_prop_lem_28 hS hR (ξ k) (he k)).continuousWithinAt h_mem_hyp_958
      filter_upwards [hc.eventually_const_lt (half_lt_self (h_mem_hyp_2086 k hk))] with w hw using fun _ => hw
  have hden : ContinuousWithinAt (fun w => 1 + matrixNormSumDef (R.p w) + ‖1 - e j w‖ ^ 2) R.Ω w₀ :=
    ((continuousOn_const.add (cont_eq_lem_56.comp_continuousOn hp)).add
      (((continuousOn_const.sub (h_step_hyp_59684 _ (he j))).norm).pow 2)).continuousWithinAt h_mem_hyp_958
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = 1 + matrixNormSumDef (R.p w₀) + ‖1 - e j w₀‖ ^ 2 + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by have := norm_lt_lem R (e j) w₀; rw [h_step_hyp_22732]; linarith
  have h_eventually_hyp_100 : ∀ᶠ w in 𝓝[R.Ω] w₀, 1 + matrixNormSumDef (R.p w) + ‖1 - e j w‖ ^ 2 < M := by
    rw [h_step_hyp_22732]; exact hden.eventually_lt_const (lt_add_one _)
  have primeDef_116 : ∀ᶠ w in 𝓝[R.Ω] w₀, L w₀ - 1 < L w :=
    (hL.continuousWithinAt h_mem_hyp_958).eventually_const_lt (sub_one_lt (L w₀))
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℝ, E = Real.exp (L w₀ - 1) := ⟨_, rfl⟩
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = ∏ k ∈ Finset.univ.erase j, (artin_galois_eq_lem_56 R (ξ k) (e k) w₀ / 2) ^ μ := ⟨_, rfl⟩
  have hB : 0 < B := by
    rw [h_step_hyp_21066]; exact Finset.prod_pos fun k hk => pow_pos (half_pos (h_mem_hyp_2086 k (Finset.ne_of_mem_erase hk))) μ
  have hE : 0 < E := by rw [h_step_hyp_46612]; exact Real.exp_pos _
  refine ⟨ConvexMeasureNs1758 ^ 2 * M ^ μ / (E * B), ?_⟩
  filter_upwards [h_step_hyp_35444, h_step_hyp_4914, h_eventually_hyp_100, primeDef_116] with w hfv hw hD h_le_hyp_10040
  rw [h_step_hyp_57262] at hfv
  obtain ⟨q, h_step_hyp_4582⟩ : ∃ q : ℝ, q = artin_galois_eq_lem_56 R (ξ j) (e j) w := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := h_step_hyp_4582 ▸ mvpoly_poly_iff_lem_110 R (ξ j) (e j) w
  have hf2 : ‖f w‖ ^ 2 ≤ ConvexMeasureNs1758 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by
    have := pow_le_pow_left₀ (norm_nonneg _) hfv 2
    calc ‖f w‖ ^ 2 ≤ (ConvexMeasureNs1758 * ‖R.p w - ξ j‖ ^ μ) ^ 2 := this
      _ = ConvexMeasureNs1758 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := by ring
  have hnq : ‖R.p w - ξ j‖ ^ 2 ≤ M * q := by
    have h_le_hyp_12776 : q * (1 + matrixNormSumDef (R.p w) + ‖1 - e j w‖ ^ 2) = matrixNormSumDef (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
      rw [h_step_hyp_4582, artin_galois_eq_lem_56]; field_simp [(norm_lt_lem R (e j) w).ne']
    calc ‖R.p w - ξ j‖ ^ 2 ≤ matrixNormSumDef (R.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
          have := sqrt_norm_le_lem_6 (R.p w - ξ j); have := sq_nonneg ‖1 - e j w‖; linarith
      _ = q * (1 + matrixNormSumDef (R.p w) + ‖1 - e j w‖ ^ 2) := h_le_hyp_12776.symm
      _ ≤ q * M := mul_le_mul_of_nonneg_left hD.le polynomial_rings_eq_lem_1442
      _ = M * q := mul_comm _ _
  have mvpoly_poly_tot_deg_le_lem_206 : q ^ μ * B ≤ ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), h_step_hyp_4582, h_step_hyp_21066]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (h_step_hyp_4582 ▸ polynomial_rings_eq_lem_1442) μ)
    exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (half_pos (h_mem_hyp_2086 k (Finset.ne_of_mem_erase ‹_›))).le μ)
      fun k hk => pow_le_pow_left₀ (half_pos (h_mem_hyp_2086 k (Finset.ne_of_mem_erase hk))).le
        (hw k (Finset.ne_of_mem_erase hk)).le μ
  have matrix_linear_eq_lem_5150 : E ≤ Real.exp (L w) := by rw [h_step_hyp_46612]; exact Real.exp_le_exp.2 h_le_hyp_10040.le
  have hP : E * (q ^ μ * B) ≤ Real.exp (L w) * ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ :=
    mul_le_mul matrix_linear_eq_lem_5150 mvpoly_poly_tot_deg_le_lem_206 (by positivity) (Real.exp_pos _).le
  have hK : 0 ≤ ConvexMeasureNs1758 ^ 2 * M ^ μ / (E * B) := by positivity
  calc ‖f w‖ ^ 2 ≤ ConvexMeasureNs1758 ^ 2 * (‖R.p w - ξ j‖ ^ 2) ^ μ := hf2
    _ ≤ ConvexMeasureNs1758 ^ 2 * (M * q) ^ μ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnq μ) (sq_nonneg _)
    _ = ConvexMeasureNs1758 ^ 2 * M ^ μ / (E * B) * (E * (q ^ μ * B)) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hK

theorem polynomial_rings_prop_of_mvpoly_poly_lem_834 (hS : IsMvpolyPolyDerivNeZeroPred) {N r : ℕ} {Y : Type} [TopologicalSpace Y] {R : MatrixLinearNs626 Y N}
    (hR : R.IsMvpolyPolyAbsNeZeroPred2) (ξ : Fin r → Space2 N) (e : Fin r → Y → ℂ) (hξ : ∀ j, MvPolynomial.eval (ξ j) R.Δ ≠ 0)
    (he : ∀ j, R.ComplexAnalyticNs154 (e j)) (matrix_linear_le_lem_662 : ∀ j, ∀ w ∈ R.abs_le_lem_6 (ξ j), e j w = 0 ∨ e j w = 1)
    (hdisj : ∀ j k w, w ∈ R.abs_le_lem_6 (ξ j) → e j w = 1 → w ∈ R.abs_le_lem_6 (ξ k) → e k w = 1 → j = k)
    {L : Y → ℝ} (hL : ContinuousOn L R.Ω) {f : Y → ℂ} {C₀ : ℝ}
    (hf : ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w)) (μ : ℕ)
    (core_arithmetic_eq_lem_15176 : ∀ j, ∀ w ∈ R.abs_le_lem_6 (ξ j), e j w = 1 → R.VanishesAt f w μ) :
    ∃ C : ℝ, ∀ w ∈ R.Ω, ‖f w‖ ^ 2 ≤ C * (Real.exp (L w) *
      ∏ j, ((matrixNormSumDef (R.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + matrixNormSumDef (R.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
  classical
  have hloc : ∀ j w₀, w₀ ∈ R.abs_le_lem_6 (ξ j) ∧ e j w₀ = 1 → ∃ K : ℝ, ∃ V ∈ 𝓝[R.Ω] w₀, ∀ w ∈ V,
      ‖f w‖ ^ 2 ≤ K * (Real.exp (L w) * ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ) := by
    rintro j w₀ ⟨hw₀, h1⟩
    obtain ⟨K, hK⟩ := exp_norm_eventually_of_cont_lem hS hR ξ e he hdisj hL μ hw₀ h1 (core_arithmetic_eq_lem_15176 j w₀ hw₀ h1)
    exact ⟨K, _, hK, fun w hw => hw⟩
  choose! K V hV hKV using hloc
  have hcov : ∀ j, ∃ c > 0, ∀ w ∈ R.Ω, c ≤ artin_galois_eq_lem_56 R (ξ j) (e j) w ∨
      ∃ w₀ ∈ R.abs_le_lem_6 (ξ j), e j w₀ = 1 ∧ w ∈ V j w₀ := fun j =>
    polynomial_rings_exists_of_mvpoly_poly_lem_102 hS hR (hξ j) (he j) (matrix_linear_le_lem_662 j) (V j) fun w₀ h1 h2 => hV j w₀ ⟨h1, h2⟩
  choose c hc0 hc using hcov
  have hfin : (⋃ j, K j '' R.abs_le_lem_6 (ξ j)).Finite := Set.finite_iUnion fun j => (hR.2.2.2 (ξ j)).image _
  obtain ⟨Kmax, h_step_hyp_35844⟩ := hfin.bddAbove
  set cc := ∏ j, c j ^ μ
  have hcc : 0 < cc := Finset.prod_pos fun j _ => pow_pos (hc0 j) μ
  refine ⟨max (max C₀ 0 / cc) (max Kmax 0), fun w hw => ?_⟩
  change ‖f w‖ ^ 2 ≤ _ * (Real.exp (L w) * ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ)
  have h_prod_le_hyp_2 : 0 ≤ Real.exp (L w) * ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => pow_nonneg (mvpoly_poly_iff_lem_110 _ _ _ _) μ)
  by_cases core_arithmetic_eq_lem_7230 : ∀ j, c j ≤ artin_galois_eq_lem_56 R (ξ j) (e j) w
  · have mvpoly_poly_tot_deg_le_lem_206 : cc ≤ ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hc0 j).le μ) fun j _ => pow_le_pow_left₀ (hc0 j).le (core_arithmetic_eq_lem_7230 j) μ
    have matrix_linear_eq_lem_5150 : Real.exp (L w) ≤ (Real.exp (L w) * ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ) / cc := by
      rw [le_div_iff₀ hcc]; exact mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (Real.exp_pos _).le
    calc ‖f w‖ ^ 2 ≤ C₀ * Real.exp (L w) := hf w hw
      _ ≤ max C₀ 0 * Real.exp (L w) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ max C₀ 0 * ((Real.exp (L w) * ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ) / cc) :=
          mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (le_max_right _ _)
      _ = max C₀ 0 / cc * (Real.exp (L w) * ∏ j, artin_galois_eq_lem_56 R (ξ j) (e j) w ^ μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h_prod_le_hyp_2
  · rw [not_forall] at core_arithmetic_eq_lem_7230
    obtain ⟨j, hj⟩ := core_arithmetic_eq_lem_7230
    rcases hc j w hw with h | ⟨w₀, hw₀, h1, hwV⟩
    · exact absurd h hj
    · calc ‖f w‖ ^ 2 ≤ K j w₀ * (Real.exp (L w) * ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ) := hKV j w₀ ⟨hw₀, h1⟩ w hwV
        _ ≤ max Kmax 0 * (Real.exp (L w) * ∏ k, artin_galois_eq_lem_56 R (ξ k) (e k) w ^ μ) :=
            mul_le_mul_of_nonneg_right ((h_step_hyp_35844 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hw₀⟩)).trans
              (le_max_left _ _)) h_prod_le_hyp_2
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h_prod_le_hyp_2

end Arithmetic2.MilnorWood.Core.PolynomialRingsNs1058
