import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldPlaceNeZero5

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_finset_le_lem_3 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (n : ℕ) (hn : n ≠ 0) (aux_sym_8380 : Finset (Ideal (𝓞 K)))
    (aux_sym_4786 : ∀ q ∈ aux_sym_8380, (n : 𝓞 K) ∉ q ∧ ¬ m ≤ q) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ p ∈ S, p.IsMaximal) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) ∧ (∀ q ∈ aux_sym_8380, q ∉ S) ∧
      AuxNs3766.AuxNs5869.numberFieldIdealDef_4 K (· ∈ S) := by
  classical
  set m0 : Ideal (𝓞 K) := m * Ideal.span {(n : 𝓞 K)} with h_step_34452
  have h_step_26873 : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hm0 : m0 ≠ ⊥ := by
    rw [h_step_34452, Ne, Ideal.mul_eq_bot]
    push Not
    exact ⟨hm, h_step_26873⟩
  set h_step_48723 := aux_sym_8380.filter (· ≠ ⊥) with h_step_43640
  set m' : Ideal (𝓞 K) := m0 * ∏ q ∈ h_step_48723, q with h_step_54571
  have hm' : m' ≠ ⊥ := by
    have aux_sym_8200 : (∏ q ∈ h_step_48723, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    exact mul_ne_zero (show m0 ≠ 0 from hm0) aux_sym_8200
  obtain ⟨T, hT, -, h_step_19373⟩ := AuxNs3766.AuxNs5869.aux_lem_11271 (M := K) m' hm'
  have h_step_54061 : m0 ≠ 0 := hm0
  have hA : ∀ p : Ideal (𝓞 K), p.IsMaximal → m0 ≤ p →
      p ∈ UniqueFactorizationMonoid.normalizedFactors m0 := by
    intro p hp hle
    have hp0 : p ≠ ⊥ := by
      rintro rfl
      exact hm0 (le_bot_iff.mp hle)
    have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h_step_54061
      hpr.irreducible (Ideal.dvd_iff_le.mpr hle)
    rwa [associated_iff_eq.mp hpq]
  have hB : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors m0, q.IsMaximal ∧ m0 ≤ q := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have aux_sym_2439 : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
    refine ⟨(Ideal.isPrime_of_prime hqp).isMaximal aux_sym_2439, ?_⟩
    exact Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
  refine ⟨T ∪ (UniqueFactorizationMonoid.normalizedFactors m0).toFinset, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · exact (hB p (Multiset.mem_toFinset.mp h)).1
  · intro p hp hle
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_left hle)))
  · intro p hp hn'
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hA p hp (le_trans Ideal.mul_le_right ?_)))
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hn'
  · intro q hq h_step_32101
    rcases Finset.mem_union.mp h_step_32101 with h | h
    · have hmax := (hT q h).1
      have hnle := (hT q h).2.1
      have aux_sym_2439 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax
        (NumberField.RingOfIntegers.not_isField K)
      apply hnle
      refine le_trans Ideal.mul_le_right ?_
      apply Ideal.le_of_dvd
      have hmem : q ∈ h_step_48723 := by
        rw [h_step_43640, Finset.mem_filter]
        exact ⟨hq, aux_sym_2439⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · obtain ⟨hmax, hle⟩ := hB q (Multiset.mem_toFinset.mp h)
      rcases hmax.isPrime.mul_le.mp hle with h1 | h1
      · exact (aux_sym_4786 q hq).2 h1
      · apply (aux_sym_4786 q hq).1
        exact h1 (Ideal.subset_span (Set.mem_singleton _))
  · intro I hI
    obtain ⟨J, a, b, ha, hb, aux_sym_5952, heq, hsupp⟩ := h_step_19373 I hI
    exact ⟨J, a, b, ha, hb, aux_sym_5952, heq, fun Q hQ h_step_23533 => Finset.mem_union_left _ (hsupp Q hQ h_step_23533)⟩

end

end AuxNs288.AuxNs3937.AuxNs1215
