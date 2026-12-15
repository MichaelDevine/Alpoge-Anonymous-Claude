import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.DeductionIdealExists26

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_le_lem_66 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (n : ℕ) (hn : n ≠ 0) (MatrixLinearNs2180 : Finset (Ideal (𝓞 K)))
    (val_fld_2864 : ∀ q ∈ MatrixLinearNs2180, (n : 𝓞 K) ∉ q ∧ ¬ m ≤ q) :
    ∃ S : Finset (Ideal (𝓞 K)), (∀ p ∈ S, p.IsMaximal) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S) ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) ∧ (∀ q ∈ MatrixLinearNs2180, q ∉ S) ∧
      ArtinGaloisNs1706.WittSubspaceNs1036.IsIdealIdealExistsPred12 K (· ∈ S) := by
  classical
  set m0 : Ideal (𝓞 K) := m * Ideal.span {(n : 𝓞 K)} with h_step_hyp_38986
  have h_mem_hyp_2074 : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn
  have hm0 : m0 ≠ ⊥ := by
    rw [h_step_hyp_38986, Ne, Ideal.mul_eq_bot]
    push Not
    exact ⟨hm, h_mem_hyp_2074⟩
  set h_ne_hyp_388 := MatrixLinearNs2180.filter (· ≠ ⊥) with h_step_hyp_49312
  set m' : Ideal (𝓞 K) := m0 * ∏ q ∈ h_ne_hyp_388, q with h_step_hyp_61666
  have hm' : m' ≠ ⊥ := by
    have mvpoly_poly_tot_deg_le_lem_206 : (∏ q ∈ h_ne_hyp_388, q) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2
    exact mul_ne_zero (show m0 ≠ 0 from hm0) mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨T, hT, -, h_closed_hyp_58⟩ := ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_iff_lem_274 (M := K) m' hm'
  have h_ne_zero_hyp_2012 : m0 ≠ 0 := hm0
  have hA : ∀ p : Ideal (𝓞 K), p.IsMaximal → m0 ≤ p →
      p ∈ UniqueFactorizationMonoid.normalizedFactors m0 := by
    intro p hp hle
    have hp0 : p ≠ ⊥ := by
      rintro rfl
      exact hm0 (le_bot_iff.mp hle)
    have hpr : Prime p := Ideal.prime_of_isPrime hp0 hp.isPrime
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd h_ne_zero_hyp_2012
      hpr.irreducible (Ideal.dvd_iff_le.mpr hle)
    rwa [associated_iff_eq.mp hpq]
  have hB : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors m0, q.IsMaximal ∧ m0 ≤ q := by
    intro q hq
    have hqp : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq
    refine ⟨(Ideal.isPrime_of_prime hqp).isMaximal polynomial_rings_eq_lem_1442, ?_⟩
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
  · intro q hq h_mem_hyp_2486
    rcases Finset.mem_union.mp h_mem_hyp_2486 with h | h
    · have hmax := (hT q h).1
      have hnle := (hT q h).2.1
      have polynomial_rings_eq_lem_1442 : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hmax
        (NumberField.RingOfIntegers.not_isField K)
      apply hnle
      refine le_trans Ideal.mul_le_right ?_
      apply Ideal.le_of_dvd
      have hmem : q ∈ h_ne_hyp_388 := by
        rw [h_step_hyp_49312, Finset.mem_filter]
        exact ⟨hq, polynomial_rings_eq_lem_1442⟩
      exact Finset.dvd_prod_of_mem (fun q => q) hmem
    · obtain ⟨hmax, hle⟩ := hB q (Multiset.mem_toFinset.mp h)
      rcases hmax.isPrime.mul_le.mp hle with h1 | h1
      · exact (val_fld_2864 q hq).2 h1
      · apply (val_fld_2864 q hq).1
        exact h1 (Ideal.subset_span (Set.mem_singleton _))
  · intro I hI
    obtain ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, heq, hsupp⟩ := h_closed_hyp_58 I hI
    exact ⟨J, a, b, ha, hb, matrix_eq_zero_lem_168, heq, fun Q hQ h_le_hyp_6572 => Finset.mem_union_left _ (hsupp Q hQ h_le_hyp_6572)⟩

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
