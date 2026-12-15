import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionCardProdLePart2
import Proofs.ArtinGalois.DeductionFinrankCardLe
import Proofs.ArtinGalois.DeductionFinrankExistsIdeal
import Proofs.ArtinGalois.DeductionIdealExists26
import Proofs.ArtinGalois.DeductionIdealDvd

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

private lemma witt_subspace_ne_of_ideal_lem (K : Type) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)

private lemma witt_subspace_le_of_ideal_lem_4 (K : Type) [Field K] [NumberField K] (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (hp : p.IsMaximal) (k : ℕ) (hle : m ≤ p ^ k) : k ≤ WittSubspaceNs1036.sumDef_10 K m p := by
  have hp0 : p ≠ ⊥ := witt_subspace_ne_of_ideal_lem K p hp
  have hprime : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
  have hdvd : p ^ k ∣ m := Ideal.dvd_iff_le.mpr hle
  have hle' : UniqueFactorizationMonoid.normalizedFactors (p ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors m :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hp0) hm).mp hdvd
  have h_card_hyp_132 := Multiset.count_le_of_le p hle'
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
    Multiset.count_nsmul, Multiset.count_singleton_self, mul_one] at h_card_hyp_132
  exact h_card_hyp_132

theorem witt_subspace_eq_lem_1018 : GaloisIdealFinrankStruct6 := by
  intro K M _ _ _ _ _ _ hcyc
  classical
  obtain ⟨R, hR⟩ := WittSubspaceNs1036.abs_le_of_fin_place_lem_2 (K := K) (M := M)
  have h_le_hyp_5262 : ∀ p ∈ R, ∃ κ : ℕ, ∀ k, κ ≤ k →
      Module.finrank K M / WittSubspaceNs1036.idealCardIdealDef K M p ≤ WittSubspaceNs1036.localIndex K M p k :=
    fun p hp => (WittSubspaceNs1036.finrank_exists_of_ideal_lem hcyc p ((hR p).1 hp).1).1
  choose! κ hκ using h_le_hyp_5262
  set κ' : Ideal (𝓞 K) → ℕ := fun p => max (κ p) 1 with hκ'
  set m₀ : Ideal (𝓞 K) := ∏ p ∈ R, p ^ κ' p with hm₀
  have h_ne_hyp_238 : m₀ ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hm₀, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact witt_subspace_ne_of_ideal_lem K p ((hR p).1 hp).1)
  have h_step_hyp_27768 : ∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ IsInfPlaceIdealIdealExistsPred K M p) := by
    intro p hp
    constructor
    · intro hle
      obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.prod_le hp.isPrime).mp hle
      have hqp' : q ≤ p := Ideal.IsPrime.le_of_pow_le (hP := hp.isPrime) hqp
      have h_step_hyp_48790 : q.IsMaximal := ((hR q).1 hq).1
      have : q = p := h_step_hyp_48790.eq_of_le hp.ne_top hqp'
      subst this
      exact ((hR q).1 hq).2
    · intro h_sum_eq_zero_hyp
      have h_eq_hyp_7056 : p ∈ R := (hR p).2 ⟨hp, h_sum_eq_zero_hyp⟩
      calc m₀ ≤ p ^ κ' p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_eq_hyp_7056)
        _ ≤ p := Ideal.pow_le_self (by simp [hκ'])
  refine ⟨m₀, h_ne_hyp_238, h_step_hyp_27768, fun m hm hle => ?_⟩
  obtain ⟨T, hT, h_step_hyp_29004, h_step_hyp_7282⟩ := WittSubspaceNs1036.artin_galois_iff_lem_274 (M := M) m hm
  set S := T ∪ WittSubspaceNs1036.coreArithmeticDef_100 K m with h_step_hyp_43226
  have h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → m ≤ p :=
    fun p hp hr => hle.trans ((h_step_hyp_27768 p hp).2 hr)
  have G := WittSubspaceNs1036.card_prod_le_of_ideal_lem m hm T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) h_sum_eq_zero_hyp h_step_hyp_29004
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hmem : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hmem
      have hp0 : p ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hpr.ne_zero
      exact Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hpr) hp0
  have h_step_hyp_52528 : WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, heq, hsupp⟩ := h_step_hyp_7282 I hI
    exact ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, heq, fun Q hQ h_le_hyp_6572 => Finset.mem_union_left _ (hsupp Q hQ h_le_hyp_6572)⟩
  have h_step_hyp_10498 : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → p ∈ S := by
    intro p hp hr
    apply Finset.mem_union_right
    have h1 : 1 ≤ WittSubspaceNs1036.sumDef_10 K m p := witt_subspace_le_of_ideal_lem_4 K m p hm hp 1 (by rw [pow_one]; exact h_sum_eq_zero_hyp p hp hr)
    unfold WittSubspaceNs1036.coreArithmeticDef_100
    rw [Multiset.mem_toFinset]
    exact Multiset.count_pos.mp h1
  have U := WittSubspaceNs1036.finrank_card_le_of_ideal_lem hcyc S hS h_step_hyp_52528 h_step_hyp_10498 (WittSubspaceNs1036.sumDef_10 K m)
  set n := Module.finrank K M with hn
  set Λ := ∏ p ∈ S, WittSubspaceNs1036.localIndex K M p (WittSubspaceNs1036.sumDef_10 K m p) with hΛ
  set X := ∏ p ∈ S, n / WittSubspaceNs1036.idealCardIdealDef K M p with hX
  set I := (WittSubspaceNs1036.idealIdealDef_20 K M S (WittSubspaceNs1036.sumDef_10 K m)).relIndex (WittSubspaceNs1036.idealIdealDef_4 K S) with hI
  set h := cardIdealDef_2 K M m with hh
  set r := (IsInfPlaceIdealExistsPred K M).card with hr
  have h_le_hyp_9506 : X ≤ Λ := by
    apply Finset.prod_le_prod
    intro p hp
    by_cases hpr : IsInfPlaceIdealIdealExistsPred K M p
    · have h_eq_hyp_7056 : p ∈ R := (hR p).2 ⟨hS p hp, hpr⟩
      apply hκ p h_eq_hyp_7056
      have h1 : κ p ≤ κ' p := le_max_left _ _
      have h2 : κ' p ≤ WittSubspaceNs1036.sumDef_10 K m p := by
        apply witt_subspace_le_of_ideal_lem_4 K m p hm (hS p hp)
        exact hle.trans (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_eq_hyp_7056))
      exact h1.trans h2
    · exact (WittSubspaceNs1036.finrank_exists_of_ideal_lem hcyc p (hS p hp)).2 hpr _
  have h_norm_lt_hyp_42 : 0 < X := by
    apply Finset.prod_pos
    intro p hp
    obtain ⟨h1, h2⟩ := WittSubspaceNs1036.finrank_le_of_ideal_lem_2 (M := M) p (hS p hp)
    exact Nat.div_pos h2 h1
  have h_le_hyp_7764 : 0 < 2 ^ r := pow_pos (by norm_num) _
  have h_ideal_norm_ideal_lt_hyp_4 : 0 < I := by
    rcases Nat.eq_zero_or_pos I with h0 | h0
    · exfalso
      rw [h0, mul_zero] at G
      have : 0 < Λ * 2 ^ r := Nat.mul_pos (lt_of_lt_of_le h_norm_lt_hyp_42 h_le_hyp_9506) h_le_hyp_7764
      omega
    · exact h0
  have key : n * I ≤ h * I :=
    calc n * I ≤ X * 2 ^ r := U
      _ ≤ Λ * 2 ^ r := Nat.mul_le_mul_right _ h_le_hyp_9506
      _ ≤ h * I := G
  exact Nat.le_of_mul_le_mul_right key h_ideal_norm_ideal_lt_hyp_4

end ArtinGaloisNs1706

end Deduction
