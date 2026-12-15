module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart3

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma val_le_of_prime_spectrum_lem_56 (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) : v.valuation ℚ (m : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _

private lemma ideal_val_iff_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) < 1 ↔ (m : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _

private lemma prime_spectrum_ideal_norm_mem_of_prime_lem {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = p := by
  have hI : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have coeff_ne_zero_of_val_lem : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊤ := fun h => hp.one_lt.ne' (by rw [← hI, h, Ideal.absNorm_top])
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
  have hdvd : Ideal.absNorm M ∣ p := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  have hM1 : Ideal.absNorm M ≠ 1 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have hMp : Ideal.absNorm M = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left hM1
  have prop_fld_1538 : M ≠ ⊥ := fun h => hp.ne_zero (by rw [← hMp, h, Ideal.absNorm_bot])
  exact ⟨⟨M, hM.isPrime, prop_fld_1538⟩, hle (Ideal.mem_span_singleton_self _), hMp⟩

private lemma abelian_heights_le_lem_436 {y : ℚ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    log (naturalRadical (y.num * y.den * (y.num - y.den)).natAbs) ≤ logarithmicRadical y := by
  classical
  set m := (y.num * (y.den : ℤ) * (y.num - y.den)).natAbs with hm
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | v.valuation ℚ y ≠ 1 ∨ v.valuation ℚ (y - 1) ≠ 1} with hS
  have hfin : S.Finite := by
    refine (((prime_spectrum_val_abs_lt_lem_4 hy0).union (prime_spectrum_val_abs_lt_lem_2 y)).union
      ((prime_spectrum_val_abs_lt_lem_4 (sub_ne_zero.2 hy1)).union
        (prime_spectrum_val_abs_lt_lem_2 (y - 1)))).subset fun v core_arithmetic_eq_lem_15176 => ?_
    rcases core_arithmetic_eq_lem_15176 with h | h
    · exact Or.inl (lt_or_gt_of_ne h)
    · exact Or.inr (lt_or_gt_of_ne h)
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hmem : ∀ p ∈ m.primeFactors, ∃ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal = p := by
    intro p hp
    obtain ⟨v, h_step_hyp_45388, hvp⟩ := prime_spectrum_ideal_norm_mem_of_prime_lem (Nat.prime_of_mem_primeFactors hp)
    refine ⟨v, hfin.mem_toFinset.2 ?_, hvp⟩
    by_contra core_arithmetic_eq_lem_15176
    simp only [hS, Set.mem_ofPred_eq, not_or, not_not] at core_arithmetic_eq_lem_15176
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
    have h_cont_hyp_126 : ((y.num * y.den * (y.num - y.den) : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [hc, Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ h_step_hyp_45388
    have h1 := (ideal_val_iff_of_prime_spectrum_lem v _).2 h_cont_hyp_126
    have hnum : (y.num : ℚ) = y * ((y.den : ℤ) : ℚ) := by rw [Int.cast_natCast, Rat.mul_den_eq_num]
    have e : ((y.num * y.den * (y.num - y.den) : ℤ) : ℚ) = y * (y - 1) * ((y.den : ℤ) : ℚ) ^ 3 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, hnum]
      ring
    rw [e, map_mul, map_mul, map_pow, core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2, one_mul, one_mul] at h1
    have hden : v.valuation ℚ ((y.den : ℤ) : ℚ) < 1 := by
      by_contra h
      have h' := le_antisymm (val_le_of_prime_spectrum_lem_56 v _) (not_lt.1 h)
      rw [h', one_pow] at h1
      exact lt_irrefl _ h1
    have h_mem_hyp_3556 : v.valuation ℚ (y.num : ℚ) < 1 := by
      rw [hnum, map_mul, core_arithmetic_eq_lem_15176.1, one_mul]
      exact hden
    obtain ⟨u, w, huw⟩ := hcop
    have h_submodule_mem_hyp_24 : ((u * y.num + w * y.den : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact add_mem (v.asIdeal.mul_mem_left _ ((ideal_val_iff_of_prime_spectrum_lem v _).1 h_mem_hyp_3556))
        (v.asIdeal.mul_mem_left _ ((ideal_val_iff_of_prime_spectrum_lem v _).1 hden))
    rw [huw, Int.cast_one] at h_submodule_mem_hyp_24
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h_submodule_mem_hyp_24)
  have hsum : logarithmicRadical y = ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [logarithmicRadical, Module.finrank_self, Nat.cast_one, div_one]
    change (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) = _
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have h_integral_hyp_2 : log (naturalRadical m : ℝ) = ∑ p ∈ m.primeFactors, log (p : ℝ) := by
    rw [naturalRadical, Nat.cast_prod, Real.log_prod fun p hp => ?_]
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [h_integral_hyp_2, hsum]
  calc ∑ p ∈ m.primeFactors, log (p : ℝ)
      ≤ ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => log_natCast_nonneg p
        obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hmem p hp
        exact Finset.mem_image_of_mem _ core_arithmetic_eq_lem_15176
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_image_le_of_nonneg fun p _ => log_natCast_nonneg p

private lemma coprime_le_lem_6 {a b : ℤ} (hb : 0 < b) (hab : IsCoprime a b) (ha : a ≠ 0) (coeff_ne_zero_of_val_lem : a ≠ b) :
    ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x.Coprime z ∧ max a.natAbs b.natAbs ≤ x + z ∧
      x * z * (x + z) = (a * b * (a - b)).natAbs := by
  obtain ⟨u, w, huw⟩ := hab
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = -(x : ℤ) := ⟨a.natAbs, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = z := ⟨b.natAbs, by omega⟩
    refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨-u, w, by linear_combination huw⟩, by omega, ?_⟩
    rw [show -(x : ℤ) * z * (-(x : ℤ) - z) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  · exact absurd h ha
  · rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h' | h'
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = x := ⟨a.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = x + z := ⟨(b - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, w, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show (x : ℤ) * (x + z) * (x - (x + z)) = -((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, b = x := ⟨b.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, a = x + z := ⟨(a - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, u, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show ((x : ℤ) + z) * x * (x + z - x) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]

theorem coprime_eq_lem_50 {δ : ℝ} {K : ℕ} (hδ : 0 ≤ δ) (hK : NaturalInequalityAt δ K) : IsAbelianHeightsNeZeroPred62 ℚ δ (log ((K : ℝ) + 1)) := by
  intro y hy0 hy1
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have coeff_ne_zero_of_val_lem : y.num ≠ y.den := fun h => hy1 (by
    rw [← Rat.num_div_den y, h, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 y.den_nz)])
  obtain ⟨x, z, hx, hz, hxz, hmax, mvpoly_poly_tot_deg_le_lem_206⟩ :=
    coprime_le_lem_6 (Int.natCast_pos.2 y.den_pos) hcop (Rat.num_ne_zero.2 hy0) coeff_ne_zero_of_val_lem
  have hw := hK x z (x + z) hx hz hxz rfl
  rw [mvpoly_poly_tot_deg_le_lem_206] at hw
  have h_integral_hyp_2 := abelian_heights_le_lem_436 hy0 hy1
  set R : ℕ := naturalRadical (y.num * y.den * (y.num - y.den)).natAbs with hR
  have h_step_hyp_14068 : (0 : ℝ) < R := by
    rw [hR, naturalRadical, Nat.cast_prod]
    exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h_eq_hyp_7622 : ht y ≤ log ((x + z : ℕ) : ℝ) := by
    rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
    refine Real.log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le y.den_pos (le_max_right _ _))) ?_
    rw [Int.natAbs_natCast] at hmax
    exact_mod_cast hmax
  have h1 : log ((x + z : ℕ) : ℝ) ≤ log (((K : ℝ) + 1) * (R : ℝ) ^ (1 + δ)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x + z))
      (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [Real.log_mul hK1.ne' (by positivity), Real.log_rpow h_step_hyp_14068] at h1
  have hl : 0 ≤ log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  nlinarith [mul_le_mul_of_nonneg_left h_integral_hyp_2 (by linarith : (0 : ℝ) ≤ 1 + δ), mul_nonneg hδ hl]

end Corollaries
