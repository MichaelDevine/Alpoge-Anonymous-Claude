import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlace37

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem ideal_ne_zero_lem_2 {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (aux_sym_6804 : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, h_step_32617, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr h_step_32617)
  have h_step_51567 : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have h_step_3350 : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, aux_sym_5952⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h_step_3350)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at aux_sym_5952
    exact hc0 aux_sym_5952
  · rw [aux_sym_5952, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [aux_sym_5952]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem aux_lem_21106 {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (aux_sym_6804 : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ aux_sym_7350 : (Ideal R)⁰, ClassGroup.mk0 aux_sym_7350 = c :=
    fun c => ClassGroup.mk0_surjective c
  choose aux_sym_7350 hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (aux_sym_7350 c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine ideal_ne_zero_lem_2 N _ ?_ aux_sym_6804
    have := nonZeroDivisors.coe_ne_zero (aux_sym_7350 c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb aux_sym_5952 he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro aux_sym_6704 h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨aux_sym_5952 c, hcop c⟩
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

theorem aux_lem_11271 (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ idealDef_114 K M p) ∧
    numberFieldIdealDef_4 M (fun Q => Q.under (𝓞 K) ∈ T) ∧ numberFieldIdealDef_4 K (· ∈ T) := by
  classical
  obtain ⟨aux_sym_7579, h_step_12408⟩ := aux_lem_20938 (K := K) (M := M)
  have h_step_16461 : ∀ p ∈ aux_sym_7579, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((h_step_12408 p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set aux_sym_6374 : Ideal (𝓞 K) := m * ∏ p ∈ aux_sym_7579, p with aux_sym_1206
  have h_step_55064 : aux_sym_6374 ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, aux_sym_1206]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact h_step_16461 p hp
  set aux_sym_941 : Ideal (𝓞 M) := aux_sym_6374.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have h_step_28255 : aux_sym_941 ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact h_step_55064
  obtain ⟨h_step_12270, h_step_50459, h_step_571⟩ := aux_lem_21106 aux_sym_6374 h_step_55064
  obtain ⟨aux_sym_5618, h_step_39473, h_step_14536⟩ := aux_lem_21106 aux_sym_941 h_step_28255
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ aux_sym_6374 ≤ p → ¬ m ≤ p ∧ ¬ idealDef_114 K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((h_step_12408 p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨h_step_12270.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    aux_sym_5618.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, aux_sym_5952, h_step_53116⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_50459 J aux_sym_5952).1] at h_step_53116
      have hp0 : p ≠ ⊥ := fun h0 => (h_step_50459 J aux_sym_5952).1 (eq_bot_iff.mpr (h0 ▸ h_step_53116.2))
      have hmax : p.IsMaximal := h_step_53116.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (h_step_50459 J aux_sym_5952).2]
      exact sup_le h_step_53116.2 hN
    · obtain ⟨J, aux_sym_5952, h_step_53116⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h_step_53116
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_39473 J aux_sym_5952).1] at hQ
      have h_step_17208 : Q ≠ ⊥ := fun h0 => (h_step_39473 J aux_sym_5952).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have h_step_39640 : Q.IsMaximal := hQ.1.isMaximal h_step_17208
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => h_step_39640.ne_top ?_⟩
      rw [eq_top_iff, ← (h_step_39473 J aux_sym_5952).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, aux_sym_5952, a, b, ha, hb, he⟩ := h_step_14536 I hI
    refine ⟨J, a, b, ha, hb, (h_step_39473 J aux_sym_5952).1, he, fun Q hQ h_step_23533 => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, aux_sym_5952, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_39473 J aux_sym_5952).1]
    exact ⟨hQ.isPrime, h_step_23533⟩
  · intro I hI
    obtain ⟨J, aux_sym_5952, a, b, ha, hb, he⟩ := h_step_571 I hI
    refine ⟨J, a, b, ha, hb, (h_step_50459 J aux_sym_5952).1, he, fun Q hQ h_step_23533 => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, aux_sym_5952, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (h_step_50459 J aux_sym_5952).1]
    exact ⟨hQ.isPrime, h_step_23533⟩

end AuxNs5869

end AuxNs3766

end AuxNs288
