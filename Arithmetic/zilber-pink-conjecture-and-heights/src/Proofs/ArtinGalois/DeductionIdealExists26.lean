import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionIdealDvd

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem ideal_exists_lem_26 {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (val_fld_4070 : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, h_eq_hyp_5670, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr h_eq_hyp_5670)
  have h_ne_zero_hyp_1926 : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have h_step_hyp_3808 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h_step_hyp_3808)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at matrix_eq_zero_lem_168
    exact hc0 matrix_eq_zero_lem_168
  · rw [matrix_eq_zero_lem_168, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [matrix_eq_zero_lem_168]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem matrix_linear_prop_of_prime_lem_22 {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (val_fld_4070 : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ matrixLinearDef_1086 : (Ideal R)⁰, ClassGroup.mk0 matrixLinearDef_1086 = c :=
    fun c => ClassGroup.mk0_surjective c
  choose matrixLinearDef_1086 hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (matrixLinearDef_1086 c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine ideal_exists_lem_26 N _ ?_ val_fld_4070
    have := nonZeroDivisors.coe_ne_zero (matrixLinearDef_1086 c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb matrix_eq_zero_lem_168 he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro ConvexMeasureNs1344 h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨matrix_eq_zero_lem_168 c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem artin_galois_iff_lem_274 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ IsInfPlaceIdealIdealExistsPred K M p) ∧
    IsIdealIdealExistsPred12 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ IsIdealIdealExistsPred12 K (· ∈ T) := by
  classical
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ := abs_le_of_fin_place_lem_2 (K := K) (M := M)
  have h_ne_hyp_128 : ∀ p ∈ MatrixLinearNs1918, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((h_step_hyp_14068 p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set DerivStruct22 : Ideal (𝓞 K) := m * ∏ p ∈ MatrixLinearNs1918, p with val_fld_532
  have h_ne_hyp_450 : DerivStruct22 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, val_fld_532]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact h_ne_hyp_128 p hp
  set combinatoricsGraphDef_78 : Ideal (𝓞 M) := DerivStruct22.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have h_eq_hyp_4870 : combinatoricsGraphDef_78 ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact h_ne_hyp_450
  obtain ⟨h_eq_hyp_2150, h_step_hyp_57012, h_step_hyp_700⟩ := matrix_linear_prop_of_prime_lem_22 DerivStruct22 h_ne_hyp_450
  obtain ⟨IsMatrixLinearExistsPred296, h_step_hyp_44696, h_step_hyp_16506⟩ := matrix_linear_prop_of_prime_lem_22 combinatoricsGraphDef_78 h_eq_hyp_4870
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ DerivStruct22 ≤ p → ¬ m ≤ p ∧ ¬ IsInfPlaceIdealIdealExistsPred K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((h_step_hyp_14068 p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨h_eq_hyp_2150.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    IsMatrixLinearExistsPred296.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, matrix_eq_zero_lem_168, h_le_hyp_14680⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_hyp_57012 J matrix_eq_zero_lem_168).1] at h_le_hyp_14680
      have hp0 : p ≠ ⊥ := fun h0 => (h_step_hyp_57012 J matrix_eq_zero_lem_168).1 (eq_bot_iff.mpr (h0 ▸ h_le_hyp_14680.2))
      have hmax : p.IsMaximal := h_le_hyp_14680.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (h_step_hyp_57012 J matrix_eq_zero_lem_168).2]
      exact sup_le h_le_hyp_14680.2 hN
    · obtain ⟨J, matrix_eq_zero_lem_168, h_le_hyp_14680⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h_le_hyp_14680
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_hyp_44696 J matrix_eq_zero_lem_168).1] at hQ
      have h_ne_zero_hyp_604 : Q ≠ ⊥ := fun h0 => (h_step_hyp_44696 J matrix_eq_zero_lem_168).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have h_step_hyp_44898 : Q.IsMaximal := hQ.1.isMaximal h_ne_zero_hyp_604
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => h_step_hyp_44898.ne_top ?_⟩
      rw [eq_top_iff, ← (h_step_hyp_44696 J matrix_eq_zero_lem_168).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, matrix_eq_zero_lem_168, a, b, ha, hb, he⟩ := h_step_hyp_16506 I hI
    refine ⟨J, a, b, ha, hb, (h_step_hyp_44696 J matrix_eq_zero_lem_168).1, he, fun Q hQ h_le_hyp_6572 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, matrix_eq_zero_lem_168, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_hyp_44696 J matrix_eq_zero_lem_168).1]
    exact ⟨hQ.isPrime, h_le_hyp_6572⟩
  · intro I hI
    obtain ⟨J, matrix_eq_zero_lem_168, a, b, ha, hb, he⟩ := h_step_hyp_700 I hI
    refine ⟨J, a, b, ha, hb, (h_step_hyp_57012 J matrix_eq_zero_lem_168).1, he, fun Q hQ h_le_hyp_6572 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, matrix_eq_zero_lem_168, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_hyp_57012 J matrix_eq_zero_lem_168).1]
    exact ⟨hQ.isPrime, h_le_hyp_6572⟩

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
