import Proofs.CoreArithmetic.CoreArithmeticNs588AbelianHeights36
import Proofs.CoreArithmetic.CoreArithmeticNs1240CoeffNormNe
import Proofs.ComplexAnalytic.ComplexAnalyticNs110ComplexAnalyticEq
import Proofs.CoreArithmetic.WittSubspaceWeightsNs12CoeffEqZero
import Proofs.CoreArithmetic.CoreArithmeticNs2756NormNeZero

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2292

open Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700 CoreArithmeticNs588
open Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.WittSubspaceWeightsNs12
open Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2756

private lemma norm_le_of_sum_lem_26 {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma core_arithmetic_mem_lem_666 (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ coreArithmeticDef_76 := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma core_arithmetic_eq_of_norm_lem_36 {y : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : abelianHeightsDef_36 (HahnSeries.single n 1 * y) s = s ^ n * abelianHeightsDef_36 y s := by
  have h := map_mul (IsMvpolyPolyMemPred6 s hs hs1) ⟨_, core_arithmetic_mem_lem_666 n 1⟩ ⟨y, hy⟩
  simp only [core_arithmetic_eq_of_norm_lem] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, core_arithmetic_mem_lem_666 n 1⟩ * ⟨y, hy⟩ : coreArithmeticDef_76) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold abelianHeightsDef_36
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma norm_exists_of_coeff_lem {y c : ℂ⸨X⸩} (hy : y ∈ coreArithmeticDef_76) (hc : c ∈ coreArithmeticDef_76) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖abelianHeightsDef_36 y t / abelianHeightsDef_36 c t‖ ≤ C := by
  set k := c.order
  have hY := CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem hy k hyc
  have hC := CoreArithmeticNs1240.tendsto_coeff_ne_of_norm_lem hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have h_eq_hyp_9468 : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC h_eq_hyp_9468).norm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖abelianHeightsDef_36 y t / abelianHeightsDef_36 c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht matrix_linear_exists_lem_1318
    have h_ne_zero_hyp_1770 : t ≠ 0 := matrix_linear_exists_lem_1318
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ h_ne_zero_hyp_1770
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12)
  exact ⟨ε, hε, _, fun t ht matrix_linear_exists_lem_1318 => (hball (by simpa using ht) matrix_linear_exists_lem_1318).le⟩

theorem core_arithmetic_mem_lem_948 {f : ℂ⸨X⸩} (hf : IsIntegral coreArithmeticDef_76 f) {c : ℂ⸨X⸩}
    (hc : c ∈ coreArithmeticDef_76) (hc0 : c ≠ 0) (hcf : c * f ∈ coreArithmeticDef_76) : f ∈ coreArithmeticDef_76 := by
  classical
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · rw [core_arithmetic_eq_zero_lem_46]
    exact Subalgebra.zero_mem _
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ coreArithmeticDef_76 := Subalgebra.mul_mem _ (core_arithmetic_mem_lem_666 _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 core_arithmetic_eq_zero_lem_46),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 core_arithmetic_eq_zero_lem_46]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖abelianHeightsDef_36 (p.coeff i : ℂ⸨X⸩) t‖
  have h_ne_zero_hyp_1506 : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖abelianHeightsDef_36 y t / abelianHeightsDef_36 c t‖ ≤ G t := by
    intro t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
    have h_step_hyp_35504 : abelianHeightsDef_36 y t = t ^ (N : ℤ) * abelianHeightsDef_36 (c * f) t := core_arithmetic_eq_of_norm_lem_36 hcf N matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
    by_cases hct : abelianHeightsDef_36 c t = 0
    · rw [hct, div_zero, norm_zero]
      exact h_ne_zero_hyp_1506 t
    set φ := abelianHeightsDef_36 (c * f) t / abelianHeightsDef_36 c t with h_step_hyp_7710
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : coreArithmeticDef_76) ^ (d - i) * (⟨c * f, hcf⟩ : coreArithmeticDef_76) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have coreArithmeticDef_2274 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c coreArithmeticDef_2274]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (IsMvpolyPolyMemPred6 t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, core_arithmetic_eq_of_norm_lem] at hE
    have matrix_linear_le_lem_796 : abelianHeightsDef_36 (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (IsMvpolyPolyMemPred6 t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284)
      simpa [core_arithmetic_eq_of_norm_lem] using this
    have hlead : p.coeff d = 1 := matrix_linear_eq_lem_7668.coeff_natDegree
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : φ ^ d + ∑ i ∈ Finset.range d, abelianHeightsDef_36 (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : abelianHeightsDef_36 c t ^ d *
          (∑ i ∈ Finset.range (d + 1), abelianHeightsDef_36 (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have coreArithmeticDef_2274 : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [h_step_hyp_7710, div_pow, ← pow_sub_mul_pow (abelianHeightsDef_36 c t) coreArithmeticDef_2274]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, matrix_linear_le_lem_796, one_mul] at hsum
      linear_combination hsum
    have hφ := norm_le_of_sum_lem_26 witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [h_step_hyp_35504, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) core_arithmetic_eq_lem_1284.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, coeff_ne_zero_of_val_lem⟩ := norm_ne_zero_lem_46 hc hc0
  have hiso := ComplexAnalyticNs110.polynomial_rings_eventually_of_mvpoly_poly_lem_8 one_pos (diff_on_diff_prop_lem_2 hc)
    ⟨ε₀, hε₀, coeff_ne_zero_of_val_lem⟩
  set S : Set ℂ := {t | t = 0 ∨ abelianHeightsDef_36 c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht primeSpectrumIdealPrimeDef => ?_⟩
      rintro (h0 | h0)
      · exact primeSpectrumIdealPrimeDef (h0.trans hs0.symm)
      · exact h t ht primeSpectrumIdealPrimeDef h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht primeSpectrumIdealPrimeDef => ?_⟩
      have core_arithmetic_eq_lem_1284 : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have polynomial_rings_eq_lem_2624 : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at polynomial_rings_eq_lem_2624
        exact lt_irrefl _ polynomial_rings_eq_lem_2624
      · exact h t core_arithmetic_eq_lem_1284 primeSpectrumIdealPrimeDef h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => abelianHeightsDef_36 y t / abelianHeightsDef_36 c t) (ball 0 1 \ S) :=
    ((diff_on_diff_prop_lem_2 hy).mono hsub).div ((diff_on_diff_prop_lem_2 hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖abelianHeightsDef_36 y t / abelianHeightsDef_36 c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact norm_exists_of_coeff_lem hy hc hc0 hyc
    have h_eq_hyp_5872 : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have h_cont_hyp_150 : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((diff_on_diff_prop_lem_2 (p.coeff i).2).differentiableAt
        (hopen.mem_nhds h_eq_hyp_5872)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (h_cont_hyp_150.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have h_norm_lt_hyp_96 : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have primeSpectrumIdealPrimeDef : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have h_norm_lt_hyp_68 : dist t s < ‖s‖ := lt_of_lt_of_le primeSpectrumIdealPrimeDef (min_le_left _ _)
    have matrix_linear_dvd_lem_16 : dist t s < 1 - ‖s‖ := lt_of_lt_of_le primeSpectrumIdealPrimeDef (min_le_right _ _)
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at h_norm_lt_hyp_68
      exact lt_irrefl _ h_norm_lt_hyp_68
    have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at matrix_linear_dvd_lem_16
      linarith [norm_sub_rev t s]
    exact (hbound t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284).trans (hGδ h_norm_lt_hyp_96).le
  obtain ⟨g, hg, h_eq_hyp_2262⟩ := ComplexAnalyticNs110.diff_on_diff_mem_lem_6 hS hψ hb
  obtain ⟨P, hP, -, h_tot_deg_le_hyp_60⟩ := norm_ne_zero_of_diff_on_diff_lem hg
  have hD : c * P - y = 0 := by
    refine core_arithmetic_eq_zero_of_norm_lem_2 (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t matrix_linear_exists_lem_1318 ht => ?_
    have h_eq_hyp_2690 : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := coeff_ne_zero_of_val_lem t matrix_linear_exists_lem_1318 h_eq_hyp_2690
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr core_arithmetic_eq_lem_1284, by
      rintro (h | h)
      exacts [matrix_linear_exists_lem_1318 h, hct h]⟩
    have hE := map_sub (IsMvpolyPolyMemPred6 t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284) ((⟨c, hc⟩ : coreArithmeticDef_76) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [core_arithmetic_eq_of_norm_lem] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : coreArithmeticDef_76) * ⟨P, hP⟩ - ⟨y, hy⟩ : coreArithmeticDef_76) : ℂ⸨X⸩) from rfl,
      hE, h_tot_deg_le_hyp_60 t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284, h_eq_hyp_2262 t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (core_arithmetic_mem_lem_666 _ _) hP

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4.ConvexMeasureNs1032.CoreArithmeticNs1096.CoreArithmeticNs2292
