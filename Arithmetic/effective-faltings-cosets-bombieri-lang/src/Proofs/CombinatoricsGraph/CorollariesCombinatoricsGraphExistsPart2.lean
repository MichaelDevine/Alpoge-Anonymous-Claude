module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement Finset

private lemma combinatorics_graph_exists_of_prime_lem {a n p : ℕ} (hp : p.Prime) (hn : 0 < n) (ha : 1 ≤ a)
    (h : p ∣ a ^ n - 1) : ∃ d, 0 < d ∧ d ∣ n ∧ d ∣ p - 1 ∧ p ∣ a ^ d - 1 := by
  have := Fact.mk hp
  have cast_eq_one {m : ℕ} : ((a : ZMod p) ^ m = 1) ↔ p ∣ a ^ m - 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha), Nat.ModEq.comm,
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have h1 := cast_eq_one.2 h
  have hdn : orderOf (a : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h1
  refine ⟨_, Nat.pos_of_dvd_of_pos hdn hn, hdn, ZMod.orderOf_dvd_card_sub_one ?_,
    cast_eq_one.1 (pow_orderOf_eq_one _)⟩
  rintro h0
  rw [h0, zero_pow hn.ne'] at h1
  exact zero_ne_one h1

private lemma card_le_of_prime_lem_20 {a n Y : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (hY : 1 ≤ Y)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ^ n - 1 → p ≤ Y) :
    naturalRadical (a ^ n - 1) ≤ (a * Y) ^ (Y.sqrt * n.divisors.card) := by
  classical
  set s := Y.sqrt
  set τ := n.divisors.card
  have deriv_coeff_nat_deg_le_lem_6 {d : ℕ} (hd : 0 < d) : 0 < a ^ d - 1 := by
    have := Nat.pow_le_pow_left ha d
    have := Nat.one_lt_two_pow hd.ne'
    omega
  set small := fun p => ∃ d ∈ n.divisors, d ≤ s ∧ p ∣ a ^ d - 1
  have h_step_hyp_47216 : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ≤ a ^ (s * τ) := by
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ∣
        ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1) := by
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) fun p hp => ?_
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime
      · obtain ⟨d, hd, hds, hpd⟩ := (Finset.mem_filter.1 hp).2
        exact hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hd, hds⟩))
    refine (Nat.le_of_dvd (Finset.prod_pos fun d hd => deriv_coeff_nat_deg_le_lem_6 ?_) mvpoly_poly_tot_deg_le_lem_206).trans ?_
    · exact Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    calc ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1)
        ≤ (a ^ s) ^ #{d ∈ n.divisors | d ≤ s} := Finset.prod_le_pow_card _ _ _ fun d hd =>
          (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_filter.1 hd).2)
      _ ≤ (a ^ s) ^ τ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
          (Finset.card_filter_le _ _)
      _ = a ^ (s * τ) := (pow_mul _ _ _).symm
  have h_eq_hyp_6426 : ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p ≤ Y ^ (s * τ) := by
    set abs_le_lem_2164 := {p ∈ (a ^ n - 1).primeFactors | ¬ small p}
    have hsub : abs_le_lem_2164.image (fun p : ℕ => p - 1) ⊆
        (n.divisors.filter (s < ·)).biUnion fun d => {k ∈ Ioc 0 Y | d ∣ k} := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hpf, hps⟩ := Finset.mem_filter.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hpd := Nat.dvd_of_mem_primeFactors hpf
      obtain ⟨d, core_arithmetic_exists_lem_828, hdn, core_arithmetic_prop_of_abs_lem_6, h_eq_hyp_2734⟩ := combinatorics_graph_exists_of_prime_lem hpp hn (by omega) hpd
      have log_height_le_lem_26 : d ∈ n.divisors := Nat.mem_divisors.2 ⟨hdn, hn.ne'⟩
      have artin_galois_eq_lem_3870 : s < d := lt_of_not_ge fun hds => hps ⟨d, log_height_le_lem_26, hds, h_eq_hyp_2734⟩
      have := hpp.two_le
      have := h p hpp hpd
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨d, ⟨log_height_le_lem_26, artin_galois_eq_lem_3870⟩, ⟨by omega, by omega⟩, core_arithmetic_prop_of_abs_lem_6⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) abs_le_lem_2164 := fun p hp q hq hpq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).two_le
      simp only at hpq
      omega
    have hcard : #abs_le_lem_2164 ≤ s * τ := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ s fun d hd => ?_).trans ?_
      · rw [Nat.Ioc_filter_dvd_card_eq_div]
        have hlt : Y / (s + 1) < s + 1 :=
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).2 (Nat.lt_succ_sqrt Y)
        have log_height_le_lem_26 : Y / d ≤ Y / (s + 1) :=
          Nat.div_le_div_left (Finset.mem_filter.1 hd).2 (Nat.succ_pos s)
        omega
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
    calc ∏ p ∈ abs_le_lem_2164, p ≤ Y ^ #abs_le_lem_2164 := Finset.prod_le_pow_card _ _ _ fun p hp =>
          h p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
      _ ≤ Y ^ (s * τ) := Nat.pow_le_pow_right hY hcard
  calc naturalRadical (a ^ n - 1) = (∏ p ∈ (a ^ n - 1).primeFactors with small p, p) *
        ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ a ^ (s * τ) * Y ^ (s * τ) := Nat.mul_le_mul h_step_hyp_47216 h_eq_hyp_6426
    _ = (a * Y) ^ (s * τ) := (mul_pow _ _ _).symm

private lemma prime_le_lem_38 (hτ : IsCardExistsPred98) (h_integral_hyp_2 : IsCoreArithmeticExistsPred190)
    {a : ℕ} (ha : 2 ≤ a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p := by
  set h := δ / 8 with hh
  have infPlaceFinPlaceDiscrDef : 0 < h := by positivity
  obtain ⟨C, hC⟩ := hτ h infPlaceFinPlaceDiscrDef
  have val_fld_5594 : 0 ≤ C := zero_le_one.trans (by simpa using hC 1 le_rfl)
  obtain ⟨c, hc, core_arithmetic_mem_lem_832⟩ := h_integral_hyp_2 a ha (-1) (by norm_num) (1 / 2) (by norm_num)
  have ha0 : (0 : ℝ) < a := by positivity
  have h_log_lt_hyp_6 : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  set K := C * (a : ℝ) ^ h / h
  have hlim : Filter.Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop infPlaceFinPlaceDiscrDef).comp tendsto_natCast_atTop_atTop
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (h1.const_mul K).sub (h2.const_mul (Real.log c))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (half_pos h_log_lt_hyp_6)))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  by_contra h_step_hyp_23802
  push Not at h_step_hyp_23802
  set Y := ⌊(n : ℝ) ^ (2 - δ)⌋₊
  have h_step_hyp_41574 : (Y : ℝ) ≤ (n : ℝ) ^ (2 - δ) := Nat.floor_le (by positivity)
  have h_le_hyp_11368 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hnR (by linarith))
  have h_step_hyp_19300 := card_le_of_prime_lem_20 ha hn1 h_le_hyp_11368 fun p hp hpd => Nat.le_floor (h_step_hyp_23802 p hp hpd).le
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2)) ≤ naturalRadical (a ^ n - 1) := by
    have hcast : (a : ℤ) ^ n + -1 = ((a ^ n - 1 : ℕ) : ℤ) := by push_cast [deriv_coeff_nat_deg_le_lem_6]; ring
    have coeff_ne_zero_of_val_lem : (a : ℤ) ^ n + -1 ≠ 0 := by
      have : (a : ℤ) ≤ (a : ℤ) ^ n := le_self_pow₀ (by omega) (by omega)
      omega
    simpa [coreArithmeticDef_1038, hcast] using core_arithmetic_mem_lem_832 n coeff_ne_zero_of_val_lem
  set s : ℕ := Y.sqrt
  set τ : ℕ := n.divisors.card
  have h_step_hyp_60828 : (1 : ℝ) ≤ a * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast h_le_hyp_11368
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log c + n / 2 * Real.log a ≤ s * τ * Real.log (a * Y) := by
    calc Real.log c + n / 2 * Real.log a = Real.log (c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2))) := by
          rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow ha0]; ring
      _ ≤ Real.log (((a * Y) ^ (s * τ) : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (polynomial_rings_le_of_mvpoly_poly_lem_152.trans (by exact_mod_cast h_step_hyp_19300))
      _ = s * τ * Real.log (a * Y) := by push_cast; rw [Real.log_pow]; push_cast; ring
  have hs : (s : ℝ) ≤ (n : ℝ) ^ (1 - 4 * h) := by
    calc (s : ℝ) ≤ √(Y : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ √((n : ℝ) ^ (2 - δ)) := Real.sqrt_le_sqrt h_step_hyp_41574
      _ = (n : ℝ) ^ (1 - 4 * h) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul core_arithmetic_le_lem_1142.le, hh]; congr 1; ring
  have h_log_hyp_74 : Real.log (a * Y) ≤ (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
    have h_mem_hyp_2592 : (Y : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      h_step_hyp_41574.trans (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
    calc Real.log (a * Y) ≤ (a * Y : ℝ) ^ h / h := Real.log_le_rpow_div (by positivity) infPlaceFinPlaceDiscrDef
      _ ≤ (a * (n : ℝ) ^ (2 : ℝ)) ^ h / h := by gcongr
      _ = (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
          rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul core_arithmetic_le_lem_1142.le]
  have mvpoly_poly_ideal_exists_lem_42 : s * τ * Real.log (a * Y) ≤ K * (n : ℝ) ^ (1 - h) := by
    calc (s : ℝ) * τ * Real.log (a * Y)
        ≤ (n : ℝ) ^ (1 - 4 * h) * (C * (n : ℝ) ^ h) * ((a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h) :=
          mul_le_mul (mul_le_mul hs (hC n hn1) (by positivity) (by positivity)) h_log_hyp_74
            (Real.log_nonneg h_step_hyp_60828) (mul_nonneg (by positivity) (mul_nonneg val_fld_5594 (by positivity)))
      _ = K * (n : ℝ) ^ (1 - h) := by
          rw [show 1 - h = 1 - 4 * h + h + 2 * h by ring, Real.rpow_add core_arithmetic_le_lem_1142, Real.rpow_add core_arithmetic_le_lem_1142]
          simp only [K]
          field_simp
  have hmul : (K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹) * n =
      K * (n : ℝ) ^ (1 - h) - Real.log c := by
    rw [show 1 - h = -h + 1 by ring, Real.rpow_add_one core_arithmetic_le_lem_1142.ne', sub_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ core_arithmetic_le_lem_1142.ne', mul_one]
  have key := mul_lt_mul_of_pos_right (hn₀ n (le_of_max_le_left hn)) core_arithmetic_le_lem_1142
  rw [hmul] at key
  linarith

theorem combinatorics_graph_eq_lem_1404 : IsPolynomialRingsEqPred92 := by
  intro hτ h_integral_hyp_2 a ha δ hδ
  obtain ⟨n₀, hn₀⟩ :=
    prime_le_lem_38 hτ h_integral_hyp_2 ha (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨p, hp, hpd, hle⟩ := hn₀ n (le_of_max_le_left hn)
  refine ⟨p, hp, hpd, le_trans ?_ hle⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_of_max_le_right hn)
    (by linarith [min_le_left δ 1])

end Corollaries
