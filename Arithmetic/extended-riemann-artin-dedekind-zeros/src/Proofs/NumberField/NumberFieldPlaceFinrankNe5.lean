import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceLe9
import Proofs.Galois.GaloisNumberFieldPlaceLe
import Proofs.Galois.GaloisNumberFieldPlaceLe14
import Proofs.Galois.GaloisNumberFieldPlaceNeZero5
import Proofs.Galois.GaloisNumberFieldPlace37

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

private lemma ne_of_number_field_ideal_lem (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma aux_lem_30312 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ AuxNs5869.aux_sym_199 K m p := by
  have hp0 : p ≠ ⊥ := ne_of_number_field_ideal_lem K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have h_step_40890 := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h_step_40890
  exact h_step_40890

theorem aux_lem_9672 : galoisNumberFieldFinrankDef_13 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := AuxNs5869.aux_lem_20938 (K := K) (M := M)
  have h_step_18868 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / AuxNs5869.idealCardDef K M p ≤ AuxNs5869.auxDef_1900 K M p k :=
    fun p hp => (AuxNs5869.finrank_le_of_ideal_lem_3 hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using h_step_18868
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have h_step_28716 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact ne_of_number_field_ideal_lem K p ((hR p).1 hp).1)
  have h_step_24543 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ idealDef_114 K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have h_step_43181 : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := h_step_43181.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro h_step_5122
      have h_step_40546 : p ∈ R := (hR p).2 ⟨hp, h_step_5122⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_step_40546)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, h_step_28716, h_step_24543, fun m hm hle => ?_⟩
  obtain ⟨T, hT, h_step_25640, h_step_6389⟩ := AuxNs5869.aux_lem_11271 (M := M) m hm
  set S := T ∪ AuxNs5869.aux_decl_429 K m with h_step_38171
  have h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → m ≤ p :=
    fun p hp hr => hle.trans ((h_step_24543 p hp).2 hr)
  have G := AuxNs5869.card_prod_le_of_ideal_lem m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) h_step_5122 h_step_25640
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have h_step_46499 : AuxNs5869.numberFieldIdealDef_4 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, aux_sym_5952, heq, hsupp⟩ := h_step_6389 I hI
    exact ⟨J, a, b, ha, hb, aux_sym_5952, heq, fun Q hQ h_step_23533 => Finset.mem_union_left _ (hsupp Q hQ h_step_23533)⟩
  have h_step_9232 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ AuxNs5869.aux_sym_199 K m p := aux_lem_30312 K m p hm hp 1 (by rw [pow_one]; exact h_step_5122 p hp hr)
    unfold AuxNs5869.aux_decl_429
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := AuxNs5869.finrank_card_le_of_ideal_lem hcyc S hS h_step_46499 h_step_9232 (AuxNs5869.aux_sym_199 K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, AuxNs5869.auxDef_1900 K M p (AuxNs5869.aux_sym_199 K m p) with hΛ
  set X := ∏ p ∈ S, n / AuxNs5869.idealCardDef K M p with hX
  set I := (AuxNs5869.idealSubgroupFinsetDef_3 K M S (AuxNs5869.aux_sym_199 K m)).relIndex (AuxNs5869.idealSubgroupFinsetDef K S) with hI
  set h := idealCardDef_2 K M m with hh
  set r := (placeAlgHomFinsetDef K M).card with hr
  have h_step_33834 : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : idealDef_114 K M p
    · have h_step_40546 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p h_step_40546
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ AuxNs5869.aux_sym_199 K m p := by
        apply aux_lem_30312 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_step_40546))
      exact h1.trans h2
    · exact (AuxNs5869.finrank_le_of_ideal_lem_3 hcyc p (hS p hp)).2 hpr _
  have h_step_24650 : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := AuxNs5869.finrank_le_of_ideal_lem_2 (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have h_step_27763 : 0 < 2 ^ r := pow_pos (by norm_num) _
  have h_step_14311 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le h_step_24650 h_step_33834) h_step_27763
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ h_step_33834
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key h_step_14311

end AuxNs3766

end AuxNs288
