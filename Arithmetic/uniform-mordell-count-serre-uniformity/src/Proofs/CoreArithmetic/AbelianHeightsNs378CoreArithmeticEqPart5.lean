module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open ComplexConjugate

private lemma core_arithmetic_eq_lem_10698 {a b g₁ g₂ : ℝ} (hn : a * a + b * b ≠ 0)
    (hg : g₁ * g₁ + g₂ * g₂ ≠ 0) (h : a * a + b * b = 2 * (a * g₁ + b * g₂)) :
    a / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * -g₂ +
        g₁ / (2 * (g₁ * g₁ + g₂ * g₂)) ∧
      b / (a * a + b * b) = (g₁ * b - g₂ * a) / ((a * a + b * b) * (g₁ * g₁ + g₂ * g₂)) * g₁ +
        g₂ / (2 * (g₁ * g₁ + g₂ * g₂)) := by
  have hs : a * g₁ + b * g₂ ≠ 0 := fun h₀ => hn (by rw [h, h₀, mul_zero])
  have hg' : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := by rwa [sq, sq]
  rw [h]
  constructor <;> field_simp <;> ring

private lemma core_arithmetic_eq_lem_14942 {a b n v₁ v₂ r p₁ p₂ o₁ o₂ : ℝ} (hn : n ≠ 0)
    (h₁ : o₁ + a / n = r * v₁ + p₁) (h₂ : o₂ + b / n = r * v₂ + p₂) :
    a * v₂ - b * v₁ = ((p₁ - o₁) * v₂ - (p₂ - o₂) * v₁) * n := by
  have e₁ : p₁ - o₁ = a / n - r * v₁ := by linarith
  have e₂ : p₂ - o₂ = b / n - r * v₂ := by linarith
  rw [e₁, e₂]
  field_simp
  ring

private lemma core_arithmetic_eq_lem_22194 {a b v₁ v₂ : ℝ} (core_arithmetic_eq_lem_15176 : v₁ * v₁ + v₂ * v₂ ≠ 0)
    (h : a * v₂ - b * v₁ = 0) :
    a = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₁ ∧
      b = (a * v₁ + b * v₂) / (v₁ * v₁ + v₂ * v₂) * v₂ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff core_arithmetic_eq_lem_15176, eq_div_iff core_arithmetic_eq_lem_15176]
  exact ⟨by linear_combination v₂ * h, by linear_combination -v₁ * h⟩

private lemma core_arithmetic_eq_lem_13774 {a b v₁ v₂ k : ℝ} (hk : k ≠ 0)
    (h : a * v₂ - b * v₁ = k * (a * a + b * b)) :
    (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) =
      v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k)) := by
  have e : (a - v₂ / (2 * k)) * (a - v₂ / (2 * k)) + (b - -v₁ / (2 * k)) * (b - -v₁ / (2 * k)) -
      (v₂ / (2 * k) * (v₂ / (2 * k)) + -v₁ / (2 * k) * (-v₁ / (2 * k))) =
      (a * a + b * b) - (a * v₂ - b * v₁) / k := by ring
  rw [h, mul_div_cancel_left₀ _ hk, sub_self] at e
  exact sub_eq_zero.mp e

private def coreArithmeticDef_498 (O z : ℂ) : ℂ := O + (conj (z - O))⁻¹

private lemma inj_eq_lem_250 (O z : ℂ) : coreArithmeticDef_498 O (coreArithmeticDef_498 O z) = z := by
  simp [coreArithmeticDef_498]

private lemma inj_eq_lem_224 (O : ℂ) : Function.Injective (coreArithmeticDef_498 O) :=
  Function.LeftInverse.injective (inj_eq_lem_250 O)

private lemma core_arithmetic_eq_lem_5104 (O z : ℂ) :
    (coreArithmeticDef_498 O z).re = O.re + (z.re - O.re) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [coreArithmeticDef_498, Complex.add_re, Complex.inv_re, Complex.normSq_conj, Complex.conj_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma core_arithmetic_eq_lem_760 (O z : ℂ) :
    (coreArithmeticDef_498 O z).im = O.im + (z.im - O.im) /
      ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := by
  rw [coreArithmeticDef_498, Complex.add_im, Complex.inv_im, Complex.normSq_conj, Complex.conj_im, neg_neg,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private lemma core_arithmetic_ne_zero_lem_388 {O z : ℂ} (hz : z ≠ O) :
    (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) ≠ 0 := by
  have h := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz)
  rwa [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h

private lemma norm_eq_lem_48 {O z w : ℂ} (hz : z ≠ O) (hw : w ≠ O) :
    ‖coreArithmeticDef_498 O z - coreArithmeticDef_498 O w‖ = ‖z - w‖ / (‖z - O‖ * ‖w - O‖) := by
  have hz' : conj (z - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hz)
  have hw' : conj (w - O) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hw)
  rw [coreArithmeticDef_498, coreArithmeticDef_498, add_sub_add_left_eq_sub, inv_sub_inv hz' hw', ← map_sub, ← map_mul,
    norm_div, Complex.norm_conj, Complex.norm_conj, norm_mul, sub_sub_sub_cancel_right,
    norm_sub_rev w z]

private lemma core_arithmetic_eq_of_norm_lem_30 {O c z : ℂ} (hz : z ≠ O) (hc : ‖z - c‖ = ‖O - c‖) :
    ∃ r : ℝ, coreArithmeticDef_498 O z =
      r * (Complex.I * (c - O)) + (O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ)) := by
  have hn := core_arithmetic_ne_zero_lem_388 hz
  have h_step_hyp_41202 : (z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im) =
      2 * ((z.re - O.re) * (c.re - O.re) + (z.im - O.im) * (c.im - O.im)) := by
    have h := congrArg (· ^ 2) hc
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h
    linear_combination h
  have hg : (c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im) ≠ 0 := by
    intro h
    have h₁ : c.re - O.re = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    have h₂ : c.im - O.im = 0 := by
      nlinarith [mul_self_nonneg (c.re - O.re), mul_self_nonneg (c.im - O.im)]
    apply hn
    rw [h_step_hyp_41202, h₁, h₂]
    ring
  obtain ⟨h₁, h₂⟩ := core_arithmetic_eq_lem_10698 hn hg h_step_hyp_41202
  refine ⟨((c.re - O.re) * (z.im - O.im) - (c.im - O.im) * (z.re - O.re)) /
    (((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) *
      ((c.re - O.re) * (c.re - O.re) + (c.im - O.im) * (c.im - O.im))), ?_⟩
  apply Complex.ext
  · simp only [core_arithmetic_eq_lem_5104, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₁
  · simp only [core_arithmetic_eq_lem_760, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.normSq_apply]
    linear_combination h₂

private lemma core_arithmetic_prop_lem_3370 {O : ℂ} {U A : Set ℂ}
    (hA : Collinear ℝ A) (hU : ∀ z ∈ U, z ≠ O → coreArithmeticDef_498 O z ∈ A) :
    Collinear ℝ U ∨ EuclideanGeometry.Cospherical U := by
  obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd A).1 hA
  have hU' : ∀ z ∈ U, z ≠ O → ∃ r : ℝ, coreArithmeticDef_498 O z = r * v + p := fun z hz h_mem_hyp_2126 => by
    obtain ⟨r, hr⟩ := hp _ (hU z hz h_mem_hyp_2126)
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  rcases eq_or_ne v 0 with rfl | core_arithmetic_eq_lem_15176
  · refine Or.inl ((collinear_pair ℝ O (coreArithmeticDef_498 O p)).subset fun z hz => ?_)
    by_cases h_mem_hyp_2126 : z = O
    · exact Or.inl h_mem_hyp_2126
    obtain ⟨r, hr⟩ := hU' z hz h_mem_hyp_2126
    rw [mul_zero, zero_add] at hr
    refine Or.inr ?_
    rw [← hr, inj_eq_lem_250]
    exact Set.mem_singleton z
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (p.re - O.re) * v.im - (p.im - O.im) * v.re := ⟨_, rfl⟩
  have h_step_hyp_10702 : ∀ z ∈ U, (z.re - O.re) * v.im - (z.im - O.im) * v.re =
      k * ((z.re - O.re) * (z.re - O.re) + (z.im - O.im) * (z.im - O.im)) := fun z hz => by
    by_cases h_mem_hyp_2126 : z = O
    · simp [h_mem_hyp_2126]
    obtain ⟨r, hr⟩ := hU' z hz h_mem_hyp_2126
    have h₁ := congrArg Complex.re hr
    have h₂ := congrArg Complex.im hr
    simp only [core_arithmetic_eq_lem_5104, core_arithmetic_eq_lem_760, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h₁ h₂
    rw [hk]
    linear_combination core_arithmetic_eq_lem_14942 (core_arithmetic_ne_zero_lem_388 h_mem_hyp_2126) h₁ h₂
  have h_eq_hyp_8526 : v.re * v.re + v.im * v.im ≠ 0 := by
    have h := Complex.normSq_eq_zero.not.mpr core_arithmetic_eq_lem_15176
    rwa [Complex.normSq_apply] at h
  rcases eq_or_ne k 0 with hk₀ | hk₀
  · refine Or.inl ((collinear_iff_exists_forall_eq_smul_vadd U).2 ⟨O, v, fun z hz => ?_⟩)
    have h := h_step_hyp_10702 z hz
    rw [hk₀, zero_mul] at h
    obtain ⟨h₁, h₂⟩ := core_arithmetic_eq_lem_22194 h_eq_hyp_8526 h
    refine ⟨((z.re - O.re) * v.re + (z.im - O.im) * v.im) / (v.re * v.re + v.im * v.im), ?_⟩
    rw [vadd_eq_add, Complex.real_smul]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₁
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination h₂
  · refine Or.inr ⟨O + ⟨v.im / (2 * k), -v.re / (2 * k)⟩,
      ‖(⟨v.im / (2 * k), -v.re / (2 * k)⟩ : ℂ)‖, fun z hz => ?_⟩
    have h := core_arithmetic_eq_lem_13774 hk₀ (h_step_hyp_10702 z hz)
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination h

theorem ncard_lt_lem_6 : IsPolynomialRingsEqPred874 := by
  intro B hL S T hS hTS hB hT
  have hB' : (B : ℕ∞) < T.encard := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ B)) hB
  rcases hT with hT | ⟨c, ρ, hc⟩
  · obtain ⟨T', h_step_hyp_51074, hcard, hT'⟩ := hL S T hS hTS hB' hT
    exact ⟨T', h_step_hyp_51074, hcard, Or.inl hT'⟩
  obtain ⟨O, h_prod_mem_hyp_44⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hB').ne'
  have h_step_hyp_34482 := hTS h_prod_mem_hyp_44
  have log_height_finrank_le_lem_62 : IsNormExistsPred32 (coreArithmeticDef_498 O '' (S \ {O})) := by
    rintro _ ⟨z, ⟨h_step_hyp_3496, h_mem_hyp_2126⟩, rfl⟩ _ ⟨w, ⟨h_step_hyp_60128, h_ideal_mem_hyp_32⟩, rfl⟩
    obtain ⟨q, hq⟩ := hS z h_step_hyp_3496 w h_step_hyp_60128
    obtain ⟨q₁, hq₁⟩ := hS z h_step_hyp_3496 O h_step_hyp_34482
    obtain ⟨q₂, hq₂⟩ := hS w h_step_hyp_60128 O h_step_hyp_34482
    refine ⟨q / (q₁ * q₂), ?_⟩
    rw [norm_eq_lem_48 h_mem_hyp_2126 h_ideal_mem_hyp_32, hq, hq₁, hq₂]
    push_cast
    rfl
  have h_step_hyp_45128 : Collinear ℝ (coreArithmeticDef_498 O '' (T \ {O})) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨O + (c - O) / ((2 * Complex.normSq (c - O) : ℝ) : ℂ), Complex.I * (c - O), ?_⟩
    rintro _ ⟨z, ⟨h_eq_hyp_6356, h_mem_hyp_2126⟩, rfl⟩
    have deriv_card_coeff_prop_lem : ‖z - c‖ = ‖O - c‖ := by
      rw [← Complex.dist_eq, ← Complex.dist_eq, hc z h_eq_hyp_6356, hc O h_prod_mem_hyp_44]
    obtain ⟨r, hr⟩ := core_arithmetic_eq_of_norm_lem_30 h_mem_hyp_2126 deriv_card_coeff_prop_lem
    exact ⟨r, by rw [hr, vadd_eq_add, Complex.real_smul]⟩
  have hcard : (B : ℕ∞) < (coreArithmeticDef_498 O '' (T \ {O})).encard := by
    rw [(inj_eq_lem_224 O).encard_image]
    refine lt_of_not_ge fun h => hB.not_ge ?_
    rw [← Set.encard_sdiff_singleton_add_one h_prod_mem_hyp_44]
    push_cast
    gcongr
  obtain ⟨T'', h_step_hyp_53280, h_step_hyp_50298, hT''⟩ :=
    hL _ _ log_height_finrank_le_lem_62 (Set.image_mono fun z hz => ⟨hTS hz.1, hz.2⟩) hcard h_step_hyp_45128
  refine ⟨{z ∈ S | z = O ∨ coreArithmeticDef_498 O z ∈ T''}, fun z hz => hz.1, ?_,
    core_arithmetic_prop_lem_3370 hT'' fun z hz h_mem_hyp_2126 => hz.2.resolve_left h_mem_hyp_2126⟩
  calc (S \ {z ∈ S | z = O ∨ coreArithmeticDef_498 O z ∈ T''}).encard
      = (coreArithmeticDef_498 O '' (S \ {z ∈ S | z = O ∨ coreArithmeticDef_498 O z ∈ T''})).encard :=
        ((inj_eq_lem_224 O).encard_image _).symm
    _ ≤ (coreArithmeticDef_498 O '' (S \ {O}) \ T'').encard := by
      refine Set.encard_le_encard ?_
      rintro _ ⟨z, ⟨h_step_hyp_3496, hz⟩, rfl⟩
      obtain ⟨h_mem_hyp_2126, h_eq_hyp_6356⟩ := not_or.mp fun h => hz ⟨h_step_hyp_3496, h⟩
      exact ⟨⟨z, ⟨h_step_hyp_3496, h_mem_hyp_2126⟩, rfl⟩, h_eq_hyp_6356⟩
    _ ≤ 4 := h_step_hyp_50298

end Corollaries.AbelianHeightsNs378
