module
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

public section

namespace Arithmetic2.AbelianHeights

open NumberField

private theorem ideal_prime_ne_lem_6 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have h_step_hyp_2918 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, h_step_hyp_29812⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, h_step_hyp_55370, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, h_step_hyp_48448⟩ := (h_step_hyp_29812 Q).mp h_step_hyp_55370
      have : Q.IsPrime := hQ.1
      have h_ne_zero_hyp_604 : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have h_step_hyp_44898 : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 h_ne_zero_hyp_604
      exact h_step_hyp_48448 (h_step_hyp_44898.eq_of_le h_step_hyp_2918.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (h_step_hyp_2918.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have h_submodule_mem_hyp_24 : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h_submodule_mem_hyp_24
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have matrix_linear_eq_lem_13028 : z - 1 = -y := by rw [← hyz]; ring
    rw [matrix_linear_eq_lem_13028]
    exact neg_mem hy
  · intro Q hQ h_mem_hyp_2872 hQP
    have h_step_hyp_55370 : Q ∈ T := (h_step_hyp_29812 Q).mpr ⟨⟨hQ, ⟨h_mem_hyp_2872.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_step_hyp_55370)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem matrix_linear_eq_lem_8902 : IsArtinGaloisEqPred898 := by
  intro h_step_hyp_4524 h_step_hyp_6154 h_step_hyp_7398 h_step_hyp_396 F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, h_mem_hyp_2074⟩ := h_step_hyp_396 F L P hP j m hm hm1
  obtain ⟨s, h_step_hyp_59778, hs1, h_le_hyp_532⟩ := ideal_prime_ne_lem_6 (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := h_step_hyp_4524 F L P m s hs1 h_le_hyp_532
  have h_step_hyp_58458 : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply h_step_hyp_7398 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have h_step_hyp_22396 : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := h_step_hyp_6154 F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [h_mem_hyp_2074, mul_comm s x]
    exact Ideal.mul_mem_mul hx h_step_hyp_59778)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have h_step_hyp_57022 : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact h_step_hyp_22396 (by simpa using sub_mem h_step_hyp_57022 h_step_hyp_58458)

end Arithmetic2.AbelianHeights
