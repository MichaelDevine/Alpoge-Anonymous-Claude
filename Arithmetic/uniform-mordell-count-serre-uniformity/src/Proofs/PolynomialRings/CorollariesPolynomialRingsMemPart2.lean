module
public import Proofs.AbelianHeights.CorollariesPrimeStruct88

@[expose] public section

namespace Corollaries

open PeriodPair

private lemma polynomial_rings_mem_lem_298 (L : PeriodPair) (k : ℤ) {x : ℂ} (hx : x ∈ L.lattice) :
    (k : ℂ) * x ∈ L.lattice := by
  rw [← zsmul_eq_mul]
  exact L.lattice.smul_mem k hx

private lemma polynomial_rings_exists_lem_68 (ζ : ℂ) (a b : ℤ) (p : ℕ)
    (h_mem_hyp_3830 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    ∃ ζ' : ℂ, (∃ m n : ℤ, ζ' = m + n * ζ) ∧ ((a : ℂ) + b * ζ) * (a + b * ζ') = p ∧
      starRingEnd ℂ ζ = ζ' := by
  rcases h_mem_hyp_3830 with ⟨hζ, hn⟩ | ⟨hζ, hn⟩
  · refine ⟨-ζ, ⟨0, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have mvpoly_poly_tot_deg_le_lem_206 : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp mvpoly_poly_tot_deg_le_lem_206 with h | h
      · exfalso
        have core_arithmetic_eq_of_has_deriv_lem : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hζ
        simp [sq, core_arithmetic_eq_of_has_deriv_lem] at core_arithmetic_eq_of_has_deriv_lem_2
        nlinarith [mul_self_nonneg ζ.re]
      · linear_combination h
  · refine ⟨-1 - ζ, ⟨-1, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 - a * b + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + starRingEnd ℂ ζ + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have mvpoly_poly_tot_deg_le_lem_206 : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ + 1) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp mvpoly_poly_tot_deg_le_lem_206 with h | h
      · exfalso
        have core_arithmetic_eq_of_has_deriv_lem : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hζ
        simp [sq, core_arithmetic_eq_of_has_deriv_lem] at core_arithmetic_eq_of_has_deriv_lem_2
        nlinarith [sq_nonneg (ζ.re + 1 / 2)]
      · linear_combination h

private lemma polynomial_rings_mem_of_norm_lem (L : PeriodPair) (c : ℂ) (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    ¬ ∀ w ∈ L.lattice, c * w ∈ L.lattice := by
  intro h
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hmem : ∀ n : ℕ, c ^ n * L.ω₁ ∈ L.lattice := by
    intro n
    induction n with
    | zero => simpa using L.ω₁_mem_lattice
    | succ n ih => rw [pow_succ', mul_assoc]; exact h _ ih
  let s : ℕ → L.lattice := fun n => ⟨c ^ n * L.ω₁, hmem n⟩
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hs : Function.Injective s := by
    intro m n hmn
    have h1 : c ^ m * L.ω₁ = c ^ n * L.ω₁ := congrArg Subtype.val hmn
    have h2 : c ^ m = c ^ n := mul_right_cancel₀ hω h1
    have h3 : ‖c‖ ^ m = ‖c‖ ^ n := by rw [← norm_pow, ← norm_pow, h2]
    exact (pow_right_strictAnti₀ hpos hc).injective h3
  have hsum := (L.hasSum_sumInvPow 0 (r := 3) (by norm_num)).summable
  have ht := (hsum.tendsto_cofinite_zero.comp hs.tendsto_cofinite)
  rw [Nat.cofinite_eq_atTop] at ht
  have hε : (0 : ℝ) < (‖L.ω₁‖ ^ 3)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.mp ht) _ hε)
  have hn' := hn n le_rfl
  simp only [Function.comp_apply, s, sub_zero, dist_zero_right, norm_inv, norm_pow,
    norm_mul] at hn'
  have hle : (‖c‖ ^ n) ^ 3 ≤ 1 := pow_le_one₀ (by positivity)
    (pow_le_one₀ hpos.le hc.le)
  have h_step_hyp_25444 : 0 < ‖L.ω₁‖ ^ 3 := by positivity
  have : (‖L.ω₁‖ ^ 3)⁻¹ ≤ ((‖c‖ ^ n * ‖L.ω₁‖) ^ 3)⁻¹ := by
    rw [mul_pow]
    apply inv_anti₀ (by positivity)
    calc (‖c‖ ^ n) ^ 3 * ‖L.ω₁‖ ^ 3 ≤ 1 * ‖L.ω₁‖ ^ 3 := by gcongr
      _ = ‖L.ω₁‖ ^ 3 := one_mul _
  linarith

theorem polynomial_rings_mem_of_prime_lem_2 (L : PeriodPair) (ζ : ℂ) (hζ : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice)
    (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (h_mem_hyp_3830 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p))
    (t : ℂ) (ht : t ∉ L.lattice) (matrix_linear_exists_lem_288 : (p : ℂ) * t ∈ L.lattice)
    (h_step_hyp_26230 : ((a : ℂ) + b * ζ) * t ∈ L.lattice) :
    ∀ z, ((a : ℂ) + b * ζ) * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice := by
  obtain ⟨ζ', ⟨m, n, hζ'⟩, mvpoly_poly_tot_deg_le_lem_206, hconj⟩ := polynomial_rings_exists_lem_68 ζ a b p h_mem_hyp_3830
  set κ : ℂ := (a : ℂ) + b * ζ with hκ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_step_hyp_47942 : ∀ (u v : ℤ) (x : ℂ), (∀ w ∈ L.lattice, x * w ∈ L.lattice) →
      ∀ w ∈ L.lattice, ((u : ℂ) + v * x) * w ∈ L.lattice := by
    intro u v x hx w hw
    rw [add_mul, mul_assoc]
    exact add_mem (polynomial_rings_mem_lem_298 L u hw) (polynomial_rings_mem_lem_298 L v (hx w hw))
  have h_le_hyp_11166 : ∀ w ∈ L.lattice, κ * w ∈ L.lattice := h_step_hyp_47942 a b ζ hζ
  have h_mem_hyp_520 : ∀ w ∈ L.lattice, ζ' * w ∈ L.lattice := by
    intro w hw
    rw [hζ']
    exact h_step_hyp_47942 m n ζ hζ w hw
  have h_mem_hyp_2972 : ∀ w ∈ L.lattice, ((a : ℂ) + b * ζ') * w ∈ L.lattice := h_step_hyp_47942 a b ζ' h_mem_hyp_520
  intro z
  constructor
  · intro hz
    have IsConvexMeasureExistsPred82 : (p : ℂ) * z ∈ L.lattice := by
      have := h_mem_hyp_2972 _ hz
      rwa [← mul_assoc, mul_comm _ κ, mvpoly_poly_tot_deg_le_lem_206] at this
    obtain ⟨t1, t2, hT⟩ := mem_lattice.mp matrix_linear_exists_lem_288
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, hZc⟩ := mem_lattice.mp IsConvexMeasureExistsPred82
    have hd : (p : ℤ) ∣ t1 * matrix_linear_ne_zero_lem_38 - t2 * matrix_linear_mem_lem_1776 := by
      by_contra hnd
      obtain ⟨e, f, hef⟩ := (hirr.coprime_iff_not_dvd.mpr hnd).symm
      have h_le_hyp_5262 : κ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
        exact hp0 mvpoly_poly_tot_deg_le_lem_206.symm
      have hnorm : ‖κ‖ ^ 2 = p := by
        rw [← Complex.normSq_eq_norm_sq]
        have h1 := Complex.mul_conj κ
        rw [hκ, map_add, map_mul, map_intCast, map_intCast, hconj, ← hκ,
          mvpoly_poly_tot_deg_le_lem_206] at h1
        exact_mod_cast h1.symm
      apply polynomial_rings_mem_of_norm_lem L (κ / p) (div_ne_zero h_le_hyp_5262 hp0)
      · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hn2 : ‖κ / p‖ ^ 2 = 1 / p := by
          rw [norm_div, div_pow, hnorm, Complex.norm_natCast]
          field_simp
        by_contra IsSumExistsPred28
        push Not at IsSumExistsPred28
        have : (1 : ℝ) ≤ ‖κ / p‖ ^ 2 := by nlinarith
        rw [hn2, le_div_iff₀ (by linarith)] at this
        linarith
      intro w hw
      obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, hW⟩ := mem_lattice.mp hw
      have h_eq_hyp_6462 : (e : ℂ) * ((t1 : ℂ) * matrix_linear_ne_zero_lem_38 - t2 * matrix_linear_mem_lem_1776) + f * p = 1 := by exact_mod_cast hef
      have key : κ / p * w = (e : ℂ) * (((abelianHeightsDef_260 * matrix_linear_ne_zero_lem_38 - complexAnalyticDef_38 * matrix_linear_mem_lem_1776 : ℤ) : ℂ) * (κ * t) +
          ((t1 * complexAnalyticDef_38 - t2 * abelianHeightsDef_260 : ℤ) : ℂ) * (κ * z)) + (f : ℂ) * (κ * w) := by
        rw [div_mul_eq_mul_div, div_eq_iff hp0]
        push_cast
        linear_combination (-(κ * w)) * h_eq_hyp_6462 + e * κ * ((abelianHeightsDef_260 * matrix_linear_ne_zero_lem_38 - complexAnalyticDef_38 * matrix_linear_mem_lem_1776) * hT +
          (t1 * complexAnalyticDef_38 - t2 * abelianHeightsDef_260) * hZc - (t1 * matrix_linear_ne_zero_lem_38 - t2 * matrix_linear_mem_lem_1776) * hW)
      rw [key]
      refine add_mem (polynomial_rings_mem_lem_298 L e (add_mem (polynomial_rings_mem_lem_298 L _ h_step_hyp_26230) (polynomial_rings_mem_lem_298 L _ hz)))
        (polynomial_rings_mem_lem_298 L f (h_le_hyp_11166 w hw))
    have hnot : ¬ ((p : ℤ) ∣ t1 ∧ (p : ℤ) ∣ t2) := by
      rintro ⟨⟨u1, hu1⟩, ⟨core_arithmetic_eq_lem_20322, hu2⟩⟩
      apply ht
      rw [mem_lattice]
      refine ⟨u1, core_arithmetic_eq_lem_20322, mul_left_cancel₀ hp0 ?_⟩
      rw [← hT, hu1, hu2]
      push_cast
      ring
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, (p : ℤ) ∣ matrix_linear_mem_lem_1776 - j * t1 ∧ (p : ℤ) ∣ matrix_linear_ne_zero_lem_38 - j * t2 := by
      by_cases h1 : (p : ℤ) ∣ t1
      · have h2 : ¬ (p : ℤ) ∣ t2 := fun h2 => hnot ⟨h1, h2⟩
        obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h2
        have matrix_linear_eq_lem_13028 : (p : ℤ) ∣ matrix_linear_mem_lem_1776 := by
          have : (p : ℤ) ∣ t2 * matrix_linear_mem_lem_1776 := by
            have h3 : (p : ℤ) ∣ t1 * matrix_linear_ne_zero_lem_38 := dvd_mul_of_dvd_left h1 matrix_linear_ne_zero_lem_38
            have := dvd_sub h3 hd
            rwa [sub_sub_cancel] at this
          exact (hprime.dvd_or_dvd this).resolve_left h2
        refine ⟨f * matrix_linear_ne_zero_lem_38, ?_, ?_⟩
        · exact dvd_sub matrix_linear_eq_lem_13028 (dvd_mul_of_dvd_right h1 _)
        · exact ⟨matrix_linear_ne_zero_lem_38 * e, by linear_combination (-matrix_linear_ne_zero_lem_38) * hef⟩
      · obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h1
        refine ⟨f * matrix_linear_mem_lem_1776, ⟨matrix_linear_mem_lem_1776 * e, by linear_combination (-matrix_linear_mem_lem_1776) * hef⟩, ?_⟩
        have : (p : ℤ) ∣ t1 * (matrix_linear_ne_zero_lem_38 - f * matrix_linear_mem_lem_1776 * t2) := by
          have h3 : t1 * (matrix_linear_ne_zero_lem_38 - f * matrix_linear_mem_lem_1776 * t2) = (t1 * matrix_linear_ne_zero_lem_38 - t2 * matrix_linear_mem_lem_1776) + (e * matrix_linear_mem_lem_1776 * t2) * p := by
            linear_combination (-(matrix_linear_mem_lem_1776 * t2)) * hef
          rw [h3]
          exact dvd_add hd (dvd_mul_left _ _)
        exact (hprime.dvd_or_dvd this).resolve_left h1
    obtain ⟨u1, hu1⟩ := hj1
    obtain ⟨core_arithmetic_eq_lem_20322, hu2⟩ := hj2
    refine ⟨j, mem_lattice.mpr ⟨u1, core_arithmetic_eq_lem_20322, mul_left_cancel₀ hp0 ?_⟩⟩
    have e1 : (matrix_linear_mem_lem_1776 : ℂ) - j * t1 = p * u1 := by exact_mod_cast hu1
    have e2 : (matrix_linear_ne_zero_lem_38 : ℂ) - j * t2 = p * core_arithmetic_eq_lem_20322 := by exact_mod_cast hu2
    linear_combination (-L.ω₁) * e1 - L.ω₂ * e2 + hZc - (j : ℂ) * hT
  · rintro ⟨j, hj⟩
    have : κ * z = κ * (z - j * t) + j * (κ * t) := by ring
    rw [this]
    exact add_mem (h_le_hyp_11166 _ hj) (polynomial_rings_mem_lem_298 L j h_step_hyp_26230)

end Corollaries
