import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq12
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff7
import Proofs.Galois.GaloisNumberFieldPlace37
import Proofs.NumberField.NumberFieldPlaceTendstoLe

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem subgroup_iff_lem_2 {G : Type*} [Group G] (g : G) {d : ℕ}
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

private theorem prod_mem_of_finset_lem_29 {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) : ∏ ℓ ∈ U, ℓ ∣ orderOf g :=
  (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)

private theorem subgroup_prod_iff_of_finset_lem {G : Type*} [Group G] (g : G) (U : Finset ℕ)
    (hU : U ⊆ (orderOf g).primeFactors) (k : ℕ) :
    g ^ k ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ) ↔ ∀ ℓ ∈ U, g ^ k ∈ Subgroup.zpowers (g ^ ℓ) := by
  have hℓ : ∀ ℓ ∈ U, ℓ ∣ orderOf g := fun ℓ h => Nat.dvd_of_mem_primeFactors (hU h)
  rw [subgroup_iff_lem_2 g (prod_mem_of_finset_lem_29 g U hU)]
  constructor
  · intro h ℓ h'
    exact (subgroup_iff_lem_2 g (hℓ ℓ h') k).mpr ((Finset.dvd_prod_of_mem _ h').trans h)
  · intro h
    exact Finset.prod_primes_dvd k (fun ℓ h' => (Nat.prime_of_mem_primeFactors (hU h')).prime)
      (fun ℓ h' => (subgroup_iff_lem_2 g (hℓ ℓ h') k).mp (h ℓ h'))

private theorem card_sum_lt_lem {r : ℕ} (hr : 0 < r) :
    0 < ∑ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) := by
  have hpos : ∀ ℓ ∈ r.primeFactors, (0 : ℝ) < ℓ := fun ℓ h =>
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  have key : ∀ U ∈ r.primeFactors.powerset, (-1 : ℝ) ^ U.card * ((r / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) =
      (r : ℝ) * ((∏ ℓ ∈ U, (-(1 / (ℓ : ℝ)))) * ∏ ℓ ∈ r.primeFactors \ U, (1 : ℝ)) := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hd : ∏ ℓ ∈ U, ℓ ∣ r :=
      (Finset.prod_dvd_prod_of_subset U _ (fun ℓ => ℓ) hU).trans (Nat.prod_primeFactors_dvd _)
    have aux_sym_8036 : ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (hpos ℓ (hU h)).ne'
    rw [Nat.cast_div hd aux_sym_8036, Nat.cast_prod, Finset.prod_const_one, mul_one, Finset.prod_neg,
      Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  refine mul_pos (Nat.cast_pos.mpr hr) (Finset.prod_pos fun ℓ h => ?_)
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have : 1 / (ℓ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

private theorem eventually_log_le_of_galois_lem {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (D : Subgroup Gal(M/K))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_5122 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ idealDef_114 K M v.asIdeal) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
      |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ D}.primeIdealZetaSum s -
        (Nat.card D : ℝ) * Real.log (1 / (s - 1))| ≤ C := by
  have : D.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨C, hC⟩ := finrank_eventually_le_of_galois_lem_3 (K := K) (F := IntermediateField.fixedField D) hm
  have h_step_10179 : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ D} =
      aux_sym_28.idealDef_66 K (IntermediateField.fixedField D) m := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (intermediate_field_ideal_iff_of_galois_lem hab D v.isMaximal (h_step_5122 v h1)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (intermediate_field_ideal_iff_of_galois_lem hab D v.isMaximal (h_step_5122 v h1)).mpr h2⟩
  have aux_sym_8921 : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) =
      (Nat.card Gal(M/K) : ℝ) := by
    rw [← IntermediateField.finrank_fixedField_eq_card D, IsGalois.card_aut_eq_finrank K M,
      ← Module.finrank_mul_finrank K (IntermediateField.fixedField D) M]
    push_cast
    ring
  refine ⟨(Nat.card D : ℝ) * C, hC.mono fun s hs => ?_⟩
  rw [h_step_10179, ← aux_sym_8921]
  have : (Module.finrank K (IntermediateField.fixedField D) : ℝ) * (Nat.card D : ℝ) *
        (aux_sym_28.idealDef_66 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
      (Nat.card D : ℝ) * Real.log (1 / (s - 1)) =
      (Nat.card D : ℝ) * ((Module.finrank K (IntermediateField.fixedField D) : ℝ) *
        (aux_sym_28.idealDef_66 K (IntermediateField.fixedField D) m).primeIdealZetaSum s -
        Real.log (1 / (s - 1))) := by ring
  rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem ideal_coprime_eq_of_galois_lem {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a) (g : Gal(M/K))
    {𝔞 : Ideal (𝓞 K)} (aux_sym_2510 : 𝔞 ≠ ⊥) :
    ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ IsCoprime q 𝔞 ∧ ¬ idealDef_114 K M q ∧
      ∃ u : ℕ, Nat.Coprime u (orderOf g) ∧ aux_decl_111 K M q = g ^ u := by
  classical
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨R, hR⟩ := AuxNs5869.aux_lem_20938 (K := K) (M := M)
  set m : Ideal (𝓞 K) := 𝔞 * ∏ p ∈ R, p with h_step_11530
  have h_step_52994 : ∀ p ∈ R, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hR p).1 hp).1 (RingOfIntegers.not_isField K)
  have hm : m ≠ ⊥ := by
    rw [h_step_11530, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨aux_sym_2510, ?_⟩
    rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨p, hp, h0⟩
    exact h_step_52994 p hp h0
  have h_step_5122 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      ¬ idealDef_114 K M v.asIdeal := by
    intro v aux_sym_6589 hrv
    have h_step_51284 : v.asIdeal ∈ R := (hR _).2 ⟨v.isMaximal, hrv⟩
    have hle : m ≤ v.asIdeal :=
      Ideal.le_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : Ideal (𝓞 K) => p) h_step_51284) 𝔞)
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at aux_sym_6589
    exact v.isMaximal.ne_top aux_sym_6589
  by_contra aux_sym_8036
  have hT : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsCoprime v.asIdeal m →
      aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers g →
      ∃ ℓ ∈ (orderOf g).primeFactors, aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
    intro v aux_sym_6589 hC
    by_contra h
    push Not at h
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hC
    apply aux_sym_8036
    refine ⟨v.asIdeal, v.isMaximal, aux_sym_6589.of_mul_right_left, h_step_5122 v aux_sym_6589, k, ?_, hk.symm⟩
    refine Nat.coprime_of_dvd fun ℓ hℓ h_step_15895 h_step_16932 =>
      h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, h_step_16932, hr.ne'⟩) ?_
    rw [← hk]
    exact (subgroup_iff_lem_2 g h_step_16932 k).mpr h_step_15895
  have hsub : ∀ U ∈ (orderOf g).primeFactors.powerset, U ⊆ (orderOf g).primeFactors :=
    fun U hU => Finset.mem_powerset.mp hU
  choose C hC using fun U : Finset ℕ =>
    eventually_log_le_of_galois_lem hab (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) hm h_step_5122
  have aux_sym_6647 : ∀ s : ℝ, 1 < s → ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
        aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s = 0 := by
    intro s hs
    have hsum := aux_sym_28.ideal_lem_12 K hs
    have e : ∀ U : Finset ℕ, Set.primeIdealZetaSum {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
        IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} s =
        ∑' v, Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
          (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v := fun U =>
      tsum_subtype _ (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))
    simp_rw [e, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun U _ => (hsum.indicator _).mul_left _]
    refine (tsum_congr fun v => ?_).trans tsum_zero
    by_cases aux_sym_6589 : IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers g
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr aux_sym_6589.2
      obtain ⟨h_step_2559, h_step_41150, hmem⟩ := hT v aux_sym_6589.1 aux_sym_6589.2
      have h_step_12338 : ∀ U ∈ (orderOf g).primeFactors.powerset,
          (-1 : ℝ) ^ U.card * Set.indicator {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}
            (fun v => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) v =
          ((∏ ℓ ∈ U, (-(if aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) then (1 : ℝ) else 0))) *
            ∏ ℓ ∈ (orderOf g).primeFactors \ U, (1 : ℝ)) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
        intro U hU
        rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole, Set.indicator_apply]
        have hiff : v ∈ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
            aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)} ↔
            ∀ ℓ ∈ U, aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ) := by
          have hk' : aux_decl_111 K M v.asIdeal = g ^ k := hk.symm
          show (IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) ↔ _
          rw [hk']
          exact (and_iff_right aux_sym_6589.1).trans (subgroup_prod_iff_of_finset_lem g U (hsub U hU) k)
        by_cases aux_sym_3246 : ∀ ℓ ∈ U, aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ℓ)
        · rw [ite_eq_left (hiff.mpr aux_sym_3246), ite_eq_left aux_sym_3246]
          ring
        · rw [ite_eq_right (fun h => aux_sym_3246 (hiff.mp h)), ite_eq_right aux_sym_3246]
          ring
      rw [Finset.sum_congr rfl h_step_12338, ← Finset.sum_mul, ← Finset.prod_add]
      rw [Finset.prod_eq_zero h_step_41150 (by rw [ite_eq_left hmem]; ring), zero_mul]
    · refine Finset.sum_eq_zero fun U hU => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      rintro ⟨h1, h2⟩
      refine aux_sym_6589 ⟨h1, ?_⟩
      exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _)) h2
  have aux_sym_398 : ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1), s ∈ Set.Ioi 1 ∧
      ∀ U ∈ (orderOf g).primeFactors.powerset,
        |(Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
          IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
          (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))| ≤ C U :=
    eventually_mem_nhdsWithin.and ((Filter.eventually_all_finset _).2 fun U _ => hC U)
  have hcard : ∀ U ∈ (orderOf g).primeFactors.powerset,
      Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) = orderOf g / ∏ ℓ ∈ U, ℓ := by
    intro U hU
    rw [Nat.card_zpowers, orderOf_pow_of_dvd _ (prod_mem_of_finset_lem_29 g U (hsub U hU))]
    exact Finset.prod_ne_zero_iff.mpr fun ℓ h => (Nat.prime_of_mem_primeFactors (hsub U hU h)).ne_zero
  have hc : 0 < ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) := by
    have hs : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) =
        ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
        ((orderOf g / ∏ ℓ ∈ U, ℓ : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun U hU => by rw [hcard U hU]
    rw [hs]
    exact card_sum_lt_lem hr
  have hle := aux_sym_28.le_of_eventually_nhds_lem
    (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
      (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) 0
    (∑ U ∈ (orderOf g).primeFactors.powerset, C U) (aux_sym_398.mono fun s ⟨hs, hb⟩ => by
      have h0 := aux_sym_6647 s hs
      have aux_sym_8526 : ∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))) =
          (Nat.card Gal(M/K) : ℝ) * (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | IsCoprime v.asIdeal m ∧
              aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s) -
          (∑ U ∈ (orderOf g).primeFactors.powerset, (-1 : ℝ) ^ U.card *
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ)) * Real.log (1 / (s - 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun U _ => by ring
      rw [h0, mul_zero, zero_sub] at aux_sym_8526
      have habs := Finset.abs_sum_le_sum_abs (fun U => (-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
            (Nat.card (Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)) : ℝ) * Real.log (1 / (s - 1))))
        (orderOf g).primeFactors.powerset
      rw [aux_sym_8526, abs_neg] at habs
      have hb' : ∑ U ∈ (orderOf g).primeFactors.powerset, |(-1 : ℝ) ^ U.card *
          ((Nat.card Gal(M/K) : ℝ) * {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
            IsCoprime v.asIdeal m ∧ aux_decl_111 K M v.asIdeal ∈ Subgroup.zpowers (g ^ ∏ ℓ ∈ U, ℓ)}.primeIdealZetaSum s -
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

end AuxNs3766

end AuxNs288
