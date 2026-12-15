module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_dvd_lem_38 (x y k : ℤ) (hk : x ^ 3 = y ^ 2 + k) :
    Int.gcd (y ^ 2) k *
        naturalRadical ((y ^ 2 / (Int.gcd (y ^ 2) k : ℤ)) * (k / (Int.gcd (y ^ 2) k : ℤ)) *
          (x ^ 3 / (Int.gcd (y ^ 2) k : ℤ))).natAbs ∣ (x * y * k).natAbs := by
  set g := Int.gcd (y ^ 2) k
  have hgy : (g : ℤ) ∣ y ^ 2 := Int.gcd_dvd_left _ _
  have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_right _ _
  have hgx : (g : ℤ) ∣ x ^ 3 := hk ▸ dvd_add hgy hgk
  have h_le_hyp_7400 : g ∣ (x * y * k).natAbs := Int.natCast_dvd.mp (dvd_mul_of_dvd_right hgk _)
  apply Nat.mul_dvd_of_dvd_div h_le_hyp_7400
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime) ?_
  intro p hp
  obtain ⟨hpp, hpQ, -⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.dvd_div_iff_mul_dvd h_le_hyp_7400]
  have h_dvd_hyp_204 : (p : ℤ) ∣ (y ^ 2 / g) * (k / g) * (x ^ 3 / g) := Int.natCast_dvd.mpr hpQ
  have hpr : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  by_cases hpx : (p : ℤ) ∣ x
  · have h1 : (g : ℤ) * p ∣ x * y * k :=
      (mul_dvd_mul hgk hpx).trans ⟨y, by ring⟩
    exact Int.natCast_dvd.mp (by exact_mod_cast h1)
  · have hpg : ¬ p ∣ g := fun h =>
      hpx (hpr.dvd_of_dvd_pow ((Int.natCast_dvd_natCast.mpr h).trans hgx))
    have h_dvd_hyp_62 : (p : ℤ) ∣ x * y * k := by
      rcases hpr.dvd_or_dvd h_dvd_hyp_204 with h | h
      · rcases hpr.dvd_or_dvd h with h | h
        · have hpy := hpr.dvd_of_dvd_pow (h.trans (Int.ediv_dvd_of_dvd hgy))
          exact (hpy.mul_left x).mul_right k
        · exact (h.trans (Int.ediv_dvd_of_dvd hgk)).mul_left _
      · exact absurd (hpr.dvd_of_dvd_pow (h.trans (Int.ediv_dvd_of_dvd hgx))) hpx
    exact ((hpp.coprime_iff_not_dvd.mpr hpg).symm).mul_dvd_of_dvd_of_dvd h_le_hyp_7400
      (Int.natCast_dvd.mp h_dvd_hyp_62)

private theorem core_arithmetic_le_lem_4232 {ε K M a b c g R : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : 1 ≤ g) (hR : 0 ≤ R)
    (polynomial_rings_eq_lem_5864 : a ^ 3 ≤ M) (hb2 : b ^ 2 ≤ M) (habc : M ≤ K * g * R ^ (1 + ε))
    (h_eq_hyp_9244 : g * R ≤ a * b * c) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * c ^ (1 + ε) := by
  set e := 1 + ε with he
  have he1 : 1 ≤ e := by linarith
  have he0 : 0 ≤ e := by linarith
  have h_le_hyp_6256 : g * R ^ e ≤ (a * b * c) ^ e :=
    calc g * R ^ e ≤ g ^ e * R ^ e := by
          gcongr
          calc g = g ^ (1 : ℝ) := (Real.rpow_one g).symm
            _ ≤ g ^ e := Real.rpow_le_rpow_of_exponent_le hg he1
      _ = (g * R) ^ e := (Real.mul_rpow (by linarith) hR).symm
      _ ≤ (a * b * c) ^ e := Real.rpow_le_rpow (by positivity) h_eq_hyp_9244 he0
  have ha' : a ^ e ≤ M ^ (e / 3) :=
    calc a ^ e = (a ^ ((3 : ℕ) : ℝ)) ^ (e / 3) := by
          rw [← Real.rpow_mul ha]; congr 1; push_cast; ring
      _ ≤ M ^ (e / 3) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) polynomial_rings_eq_lem_5864 (by positivity)
  have hb' : b ^ e ≤ M ^ (e / 2) :=
    calc b ^ e = (b ^ ((2 : ℕ) : ℝ)) ^ (e / 2) := by
          rw [← Real.rpow_mul hb]; congr 1; push_cast; ring
      _ ≤ M ^ (e / 2) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) hb2 (by positivity)
  have key : M ≤ K * c ^ e * M ^ (5 * e / 6) :=
    calc M ≤ K * g * R ^ e := habc
      _ = K * (g * R ^ e) := by ring
      _ ≤ K * (a * b * c) ^ e := by gcongr
      _ = K * (a ^ e * b ^ e * c ^ e) := by
          rw [Real.mul_rpow (by positivity) hc, Real.mul_rpow ha hb]
      _ ≤ K * (M ^ (e / 3) * M ^ (e / 2) * c ^ e) := by gcongr
      _ = K * c ^ e * M ^ (5 * e / 6) := by
          rw [← Real.rpow_add hM, show e / 3 + e / 2 = 5 * e / 6 by ring]; ring
  calc M ^ ((1 - 5 * ε) / 6) = M ^ ((1 : ℝ) - 5 * e / 6) := by congr 1; rw [he]; ring
    _ = M / M ^ (5 * e / 6) := by rw [Real.rpow_sub hM, Real.rpow_one]
    _ ≤ K * c ^ e := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hM _)]
        exact key

public theorem core_arithmetic_ne_zero_lem_648 : IsAbelianHeightsLePred100 := by
  intro ε K hε h_le_hyp_15370 hK habc x y hxy
  have core_arithmetic_exists_lem_758 : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hxy
  set k := x ^ 3 - y ^ 2 with hk
  set M : ℤ := max (max (|x| ^ 3) (y ^ 2)) |k|
  have h_abs_le_hyp_130 : |k| ≤ M := le_max_right _ _
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs core_arithmetic_exists_lem_758
  have hMk : |(k : ℝ)| ≤ (M : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast h_abs_le_hyp_130
  have h_lt_hyp_2154 : (0 : ℝ) < M := by linarith
  have hp0 : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have hpe : (1 - 5 * ε) / 6 ≤ 1 + ε := by linarith
  by_cases hxy0 : x = 0 ∨ y = 0
  · have h_step_hyp_39898 : M ≤ |k| := by
      rcases hxy0 with h | h
      · have h_mvpoly_poly_hyp_4 : k = -y ^ 2 := by rw [hk, h]; ring
        refine max_le (max_le ?_ ?_)     le_rfl
        · rw [h]; simp
        · rw [h_mvpoly_poly_hyp_4, abs_neg, abs_of_nonneg (sq_nonneg y)]
      · have hkx : k = x ^ 3 := by rw [hk, h]; ring
        refine max_le (max_le ?_ ?_) le_rfl
        · rw [hkx, abs_pow]
        · rw [h]; simp
    have h_abs_le_hyp_80 : (M : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h_step_hyp_39898
    calc (M : ℝ) ^ ((1 - 5 * ε) / 6) ≤ |(k : ℝ)| ^ ((1 - 5 * ε) / 6) :=
          Real.rpow_le_rpow h_lt_hyp_2154.le h_abs_le_hyp_80 hp0
      _ ≤ |(k : ℝ)| ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le schemes_curves_mem_lem_272 hpe
      _ ≤ K * |(k : ℝ)| ^ (1 + ε) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) hK
  · obtain ⟨hx, hy⟩ := not_or.mp hxy0
    have h_eq_hyp_1510 := habc (y ^ 2) k (x ^ 3) (pow_ne_zero _ hy) core_arithmetic_exists_lem_758 (pow_ne_zero _ hx)
      (by rw [hk]; ring)
    have log_height_le_lem_26 := core_arithmetic_dvd_lem_38 x y k (by rw [hk]; ring)
    have h_le_hyp_6800 : M ≤ max (max |y ^ 2| |k|) |x ^ 3| := by
      refine max_le (max_le ?_ ?_) ?_
      · rw [← abs_pow]; exact le_max_right _ _
      · exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
    have hpos : 0 < (x * y * k).natAbs :=
      Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hx hy) core_arithmetic_exists_lem_758)
    have h_eq_hyp_9244 := Nat.le_of_dvd hpos log_height_le_lem_26
    have h_le_hyp_6256 : ((Int.gcd (y ^ 2) k : ℕ) : ℝ) *
        (naturalRadical ((y ^ 2 / (Int.gcd (y ^ 2) k : ℤ)) * (k / (Int.gcd (y ^ 2) k : ℤ)) *
          (x ^ 3 / (Int.gcd (y ^ 2) k : ℤ))).natAbs : ℝ) ≤
        |(x : ℝ)| * |(y : ℝ)| * |(k : ℝ)| := by
      have h := (Nat.cast_le (α := ℝ)).mpr h_eq_hyp_9244
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] at h
      push_cast at h
      rwa [abs_mul, abs_mul] at h
    refine core_arithmetic_le_lem_4232 hε (by linarith) h_lt_hyp_2154 (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (Nat.one_le_cast.mpr (Int.gcd_pos_of_ne_zero_right _ core_arithmetic_exists_lem_758))
      (Nat.cast_nonneg _) ?_ ?_ ((Int.cast_le.mpr h_le_hyp_6800).trans (by exact_mod_cast h_eq_hyp_1510)) h_le_hyp_6256
    · have h3 : |x| ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      rw [← Int.cast_abs]; exact_mod_cast h3
    · have h2 : y ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      rw [sq_abs]; exact_mod_cast h2

end Corollaries
