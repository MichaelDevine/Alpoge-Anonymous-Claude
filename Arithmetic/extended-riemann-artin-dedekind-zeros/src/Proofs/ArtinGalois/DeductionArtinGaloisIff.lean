import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNormIdeal
import Proofs.ArtinGalois.DeductionIdealEqGalois
import Proofs.ArtinGalois.DeductionIdealDvd
import Proofs.WittSubspace.DeductionWittSubspaceLe

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem artin_galois_iff_lem_138 {G : Type*} [Group G] (g : G) {d : ℕ}
    (hd : d ∣ orderOf g) (k : ℕ) : g ^ k ∈ Subgroup.zpowers (g ^ d) ↔ d ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    have h1 : g ^ ((k : ℤ) - (d : ℤ) * j) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hj, mul_inv_cancel]
    have h2 : ((orderOf g : ℕ) : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have h3 : (d : ℤ) ∣ (k : ℤ) - (d : ℤ) * j := (Int.natCast_dvd_natCast.mpr hd).trans h2
    have h4 : (d : ℤ) ∣ (k : ℤ) := by
      have := h3.add (dvd_mul_right (d : ℤ) j)
      simpa using this
    exact Int.natCast_dvd_natCast.mp h4
  · rintro ⟨e, rfl⟩
    rw [pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) e

private theorem prod_mem_lem_368 {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) : ∏ ℓ ∈ U, ℓ ∣ orderOf g :=
  (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)

private theorem prod_iff_lem_12 {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) (k : ℕ) :
    g ^ k ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ) ↔ ∀ ℓ ∈ U, g ^ k ∈ Subgroup.zpowers (g ^ ℓ) := by
  have hℓ : ∀ ℓ ∈ U, ℓ ∣ orderOf g := fun ℓ h => Nat.dvd_of_mem_primeFactors (hU h)
  rw [artin_galois_iff_lem_138 g (prod_mem_lem_368 g U hU)]
  constructor
  · intro h ℓ h'
    exact (artin_galois_iff_lem_138 g (hℓ ℓ h') k).mpr ((Finset.dvd_prod_of_mem _ h').trans h)
  · intro h
    exact Finset.prod_primes_dvd k (fun ℓ h' => (Nat.prime_of_mem_primeFactors (hU h')).prime)
      (fun ℓ h' => (artin_galois_iff_lem_138 g (hℓ ℓ h') k).mp (h ℓ h'))

private theorem card_sum_prod_lt_lem {r : ℕ} (hr : 0 < r) :
    0 < ∑ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) := by
  have hpos : ∀ ℓ ∈ r.primeFactors, (0 : ℝ) < ℓ := fun ℓ h =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have key : ∀ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) =
      (r : ℝ) * ((∏ ℓ ∈ U, (-(1 / (ℓ : ℝ)))) * ∏ ℓ ∈ r.primeFactors \ U, (1 : ℝ)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : ∏ ℓ ∈ U, ℓ ∣ r :=
      (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)
    have coeff_ne_zero_of_val_lem : ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (hpos ℓ (hU h)).ne'
    rw [Nat.cast_div hd coeff_ne_zero_of_val_lem, Nat.cast_prod, Finset.prod_const_one, mul_one, Finset.prod_neg,
      Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  refine mul_pos (Nat.cast_pos.mpr hr) (Finset.prod_pos fun ℓ h => ?_)
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have : 1 / (ℓ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private theorem prime_spectrum_ideal_prop_of_galois_lem {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (D : Subgroup Gal(M/K))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_sum_eq_zero_hyp : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ IsInfPlaceIdealIdealExistsPred K M v.asIdeal) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ D}.primeIdealZetaSum s -
        (Nat.card D : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  have : D.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨C, hC⟩ := ideal_finrank_le_of_galois_lem_2 (K := K) (F := IntermediateField.fixedField D) hm
  have h_closed_hyp_32 : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ D} =
      WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K (IntermediateField.fixedField D) m := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (ideal_eq_of_galois_lem_4 hab D v.isMaximal (h_sum_eq_zero_hyp v h1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (ideal_eq_of_galois_lem_4 hab D v.isMaximal (h_sum_eq_zero_hyp v h1)).mpr h2⟩
  have IsPolyCoeffNatDegLePred6 : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) =
      (Nat.card Gal(M/K) : ℝ) := by
    rw [← IntermediateField.finrank_fixedField_eq_card D, IsGalois.card_aut_eq_finrank K M,
      ← Module.finrank_mul_finrank K (IntermediateField.fixedField D) M]
    push_cast
    ring
  refine ⟨(Nat.card D : ℝ) * C, hC.mono fun s hs => ?_⟩
  rw [h_closed_hyp_32, ← IsPolyCoeffNatDegLePred6]
  have : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) *
        (WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
      (Nat.card D : ℝ) * Real.log (1 / (s - 1)) =
      (Nat.card D : ℝ) * ((Module.finrank K (IntermediateField.fixedField D) : ℝ) *
        (WittSubspaceNs4.IsPrimeSpectrumIdealCoprimeExistsPred K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))) := by ring
  rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem coprime_eq_of_galois_ideal_lem {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (g : Gal(M/K))
    {𝔞 : Ideal (𝓞 K)} (prop_fld_466 : 𝔞 ≠ ⊥) :
    ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ IsCoprime q 𝔞 ∧ ¬ IsInfPlaceIdealIdealExistsPred K M q ∧
      ∃ u : ℕ, Nat.Coprime u (orderOf g) ∧ convexMeasureDef_12 K M q = g ^ u := by
  classical
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨R, hR⟩ := WittSubspaceNs1036.abs_le_of_fin_place_lem_2 (K := K) (M := M)
  set m : Ideal (𝓞 K) := 𝔞 * ∏ p ∈ R, p with h_eq_hyp_2040
  have h_ne_zero_hyp_1972 : ∀ p ∈ R, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm : m ≠ ⊥ := by
    rw [h_eq_hyp_2040, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨prop_fld_466, ?_⟩
    rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨p, hp, h0⟩
    exact h_ne_zero_hyp_1972 p hp h0
  have h_sum_eq_zero_hyp : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ IsInfPlaceIdealIdealExistsPred K M v.asIdeal := by
    intro v core_arithmetic_eq_lem_15176 hrv
    have h_mem_hyp_3984 : v.asIdeal ∈ R := (hR _).2 ⟨v.isMaximal, hrv⟩
    have hle : m ≤ v.asIdeal :=
      Ideal.le_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Ideal (𝓞 K) => p) h_mem_hyp_3984) 𝔞)
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at core_arithmetic_eq_lem_15176
    exact v.isMaximal.ne_top core_arithmetic_eq_lem_15176
  by_contra coeff_ne_zero_of_val_lem
  have hT : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers g →
      ∃ ℓ ∈ (orderOf g).primeFactors, convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
    intro v core_arithmetic_eq_lem_15176 hC
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hC
    apply coeff_ne_zero_of_val_lem
    refine ⟨v.asIdeal, v.isMaximal, core_arithmetic_eq_lem_15176.of_mul_right_left, h_sum_eq_zero_hyp v core_arithmetic_eq_lem_15176, k, ?_, hk.symm⟩
    refine Nat.coprime_of_dvd fun ℓ hℓ h_le_hyp_4344 h_step_hyp_19148 =>
      h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, h_step_hyp_19148, hr.ne'⟩) ?_
    rw [← hk]
    exact (artin_galois_iff_lem_138 g h_step_hyp_19148 k).mpr h_le_hyp_4344
  have hsub : ∀ U ∈ (orderOf g).primeFactors.powerset, U ⊆ (orderOf g).primeFactors :=
    fun U hU => Finset.mem_powerset.mp hU
  choose C hC using fun U : Finset ℕ =>
    prime_spectrum_ideal_prop_of_galois_lem hab (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) hm h_sum_eq_zero_hyp
  have witt_subspace_eq_zero_lem_174 : ∀ s : ℝ, 1 < s → ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
        convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s = 0 := by
    intro s hs
    have hsum := WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs
    have e : ∀ U : Finset ℕ, Set.primeIdealZetaSum {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
        IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} s =
        ∑' v, Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
          (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v := fun U =>
      tsum_subtype _ (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
    simp_rw [e, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun U _ => (hsum.indicator _).mul_left _]
    refine (tsum_congr fun v => ?_).trans tsum_zero
    by_cases core_arithmetic_eq_lem_15176 : IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers g
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr core_arithmetic_eq_lem_15176.2
      obtain ⟨h_prime_hyp, h_ne_zero_hyp_1496, hmem⟩ := hT v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2
      have h_abs_hyp_36 : ∀ U ∈ (orderOf g).primeFactors.powerset,
          (-1 : ℝ) ^ U.card * Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
            (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v =
          ((∏ ℓ ∈ U, (-(if convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) then (1 : ℝ) else 0))) *
            ∏ ℓ ∈ (orderOf g).primeFactors \ U, (1 : ℝ)) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
        intro U hU
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole, Set.indicator_apply]
        have hiff : v ∈ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
            convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} ↔
            ∀ ℓ ∈ U, convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
          have hk' : convexMeasureDef_12 K M v.asIdeal = g ^ k := hk.symm
          show (IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) ↔ _
          rw [hk']
          exact (and_iff_right core_arithmetic_eq_lem_15176.1).trans (prod_iff_lem_12 g U (hsub U hU) k)
        by_cases core_arithmetic_eq_lem_7230 : ∀ ℓ ∈ U, convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ)
        · rw [ite_eq_left (hiff.mpr core_arithmetic_eq_lem_7230), ite_eq_left core_arithmetic_eq_lem_7230]
          ring
        · rw [ite_eq_right (fun h => core_arithmetic_eq_lem_7230 (hiff.mp h)), ite_eq_right core_arithmetic_eq_lem_7230]
          ring
      rw [Finset.sum_congr rfl h_abs_hyp_36, ← Finset.sum_mul, ← Finset.prod_add]
      rw [Finset.prod_eq_zero h_ne_zero_hyp_1496 (by rw [ite_eq_left hmem]; ring), zero_mul]
    · refine Finset.sum_eq_zero fun U hU => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      rintro ⟨h1, h2⟩
      refine core_arithmetic_eq_lem_15176 ⟨h1, ?_⟩
      exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)) h2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), s ∈ Set.Ioi 1 ∧
      ∀ U ∈ (orderOf g).primeFactors.powerset,
        |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
          (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))| ≤ C U :=
    eventually_mem_nhdsWithin.and ((Filter.eventually_all_finset _).2 fun U _ => hC U)
  have hcard : ∀ U ∈ (orderOf g).primeFactors.powerset,
      Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) = orderOf g / ∏ ℓ ∈ U, ℓ := by
    intro U hU
    rw [Nat.card_zpowers, orderOf_pow_of_dvd _ (prod_mem_lem_368 g U (hsub U hU))]
    exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (Nat.prime_of_mem_primeFactors (hsub U hU h)).ne_zero
  have hc : 0 < ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) := by
    have hs : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) =
        ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        ((orderOf g / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun U hU => by rw [hcard U hU]
    rw [hs]
    exact card_sum_prod_lt_lem hr
  have hle := WittSubspaceNs4.witt_subspace_le_of_log_lem
    (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) 0
    (∑ U ∈ (orderOf g).primeFactors.powerset, C U) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun s ⟨hs, hb⟩ => by
      have h0 := witt_subspace_eq_zero_lem_174 s hs
      have coreArithmeticDef_2274 : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))) =
          (Nat.card Gal(M/K) : ℝ) * (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
              convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s) -
          (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [h0, mul_zero, zero_sub] at coreArithmeticDef_2274
      have habs := Finset.abs_sum_le_sum_abs (fun U => (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))))
        (orderOf g).primeFactors.powerset
      rw [coreArithmeticDef_2274, abs_neg] at habs
      have hb' : ∑ U ∈ (orderOf g).primeFactors.powerset, |(-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ convexMeasureDef_12 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1)))| ≤
          ∑ U ∈ (orderOf g).primeFactors.powerset, C U := by
        refine Finset.sum_le_sum fun U hU => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hb U hU
      have := le_abs_self ((∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)))
      linarith)
  linarith

end

end ArtinGaloisNs1706

end Deduction
