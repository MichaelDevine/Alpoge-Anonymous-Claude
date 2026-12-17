module

public import Proofs.Galois.GaloisIntermediateFieldNumberField41

@[expose] public section

namespace aux_sym_9833

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_sum_eq_of_prime_lem {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    ∑ c : L ≃ₐ[ℚ] L, idealAlgHomPrimeDef L c p = 1 := by
  have aux_sym_8036 := ideal_card_ne_zero_of_prime_lem (L := L) hp
  simp only [idealAlgHomPrimeDef, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← ideal_alg_hom_mem_of_prime_lem hp hd,
    div_self (Nat.cast_ne_zero.mpr aux_sym_8036)]

theorem aux_lem_678 : AuxNs6334 (idealAlgHomPrimeDef L) := by
  refine ⟨fun c p => ?_, fun p => ?_, ?_⟩
  · unfold idealAlgHomPrimeDef
    split_ifs <;> positivity
  · by_cases h : p.Prime ∧ ¬ (p : ℤ) ∣ discr L
    · exact (alg_hom_sum_eq_of_prime_lem L h.1 h.2).le
    · simp only [idealAlgHomPrimeDef, h, ↓reduceIte, Finset.sum_const_zero]
      exact zero_le_one
  · refine (Nat.divisors (discr L).natAbs).finite_toSet.subset fun p hp => ?_
    obtain ⟨hpp, hs⟩ := hp
    have hd : (p : ℤ) ∣ discr L := by
      by_contra hd
      exact hs (alg_hom_sum_eq_of_prime_lem L hpp hd)
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem galois_finrank_eq_of_intermediate_field_lem (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr L) :
    (numberFieldIdealCardDef K p : ℝ) = Module.finrank ℚ L / Nat.card K.fixingSubgroup *
      ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), idealAlgHomPrimeDef L c p := by
  have := of_prime_lem_68 hp
  obtain ⟨⟨P₀, hP₀⟩⟩ : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have hg := ideal_card_ne_zero_of_prime_lem (L := L) hp
  have hsum : ∑ c ∈ (Finset.univ.filter (· ∈ K.fixingSubgroup)), idealAlgHomPrimeDef L c p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [idealAlgHomPrimeDef, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← ideal_finset_mem_of_alg_hom_lem hp hd (· ∈ K.fixingSubgroup)]
  have h1 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) *
      P₀.inertiaDeg ℤ = Module.finrank ℚ L := by
    exact_mod_cast place_finrank_mem_of_prime_lem hp hd hP₀
  have h2 : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
      ∃ c ∈ K.fixingSubgroup, IsArithFrobAt ℤ c P} : ℝ) * P₀.inertiaDeg ℤ =
      numberFieldIdealCardDef K p * Nat.card K.fixingSubgroup := by
    exact_mod_cast galois_place_mem_of_prime_lem K hp hd hP₀
  have hH : (Nat.card K.fixingSubgroup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have := hP₀.1
  have hf : (P₀.inertiaDeg ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.inertiaDeg_pos P₀ ℤ).ne'
  have hg' : (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hg
  rw [hsum, ← h1]
  field_simp
  linear_combination -1 * h2

open scoped Classical in
theorem finrank_eq_of_prime_lem {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) :
    (numberFieldIdealCardDef L p : ℝ) = if p ∈ primeDef_167 L then (Module.finrank ℚ L : ℝ) else 0 := by
  have hg := ideal_card_ne_zero_of_prime_lem (L := L) hp
  have h_step_29987 : idealAlgHomPrimeDef L 1 p =
      (Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} : ℝ) /
      Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} := by
    simp only [idealAlgHomPrimeDef, hp, hd, not_false_eq_true, and_self, ↓reduceIte]
  have hr : numberFieldIdealCardDef L p = Nat.card {P : Ideal (𝓞 L) //
      P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun P =>
      ⟨fun h => ⟨mem_of_ideal_prime_lem hp h.1 h.2,
        (alg_hom_iff_of_ideal_prime_lem hp (mem_of_ideal_prime_lem hp h.1 h.2)).mpr h.2⟩,
       fun h => ⟨h.1.1, (alg_hom_iff_of_ideal_prime_lem hp h.1).mp h.2⟩⟩)
  by_cases hex : ∃ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P
  · obtain ⟨P₀, hP₀, h1⟩ := hex
    have aux_sym_3246 : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have := hP.1
      have := hP.2
      have := hP₀.1
      have := hP₀.2
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)}) P₀ P (L ≃ₐ[ℚ] L)
      have h2 := h1.conj τ
      rwa [mul_one, mul_inv_cancel, hτ] at h2
    have h_step_47391 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun h => h.1, fun h => ⟨h, aux_sym_3246 P h⟩⟩)
    have hsplit : p ∈ primeDef_167 L :=
      ⟨hp, by rw [h_step_29987, h_step_47391, div_self (Nat.cast_ne_zero.mpr hg)]⟩
    have hf : P₀.inertiaDeg ℤ = 1 :=
      Nat.pow_right_injective hp.two_le (((place_eq_of_ideal_lem hP₀).symm.trans
        ((alg_hom_iff_of_ideal_prime_lem hp hP₀).mp h1)).trans (pow_one p).symm)
    have hn := place_finrank_mem_of_prime_lem hp hd hP₀
    rw [hf, mul_one] at hn
    simp only [hsplit, ↓reduceIte]
    rw [hr, h_step_47391, hn]
  · have hr0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun P => hex ⟨P.1, P.2.1, P.2.2⟩⟩
    have hns : p ∉ primeDef_167 L := fun h => by
      have h2 := h.2
      rw [h_step_29987, hr0, Nat.cast_zero, zero_div] at h2
      exact zero_ne_one h2
    simp only [hns, ↓reduceIte]
    rw [hr, hr0, Nat.cast_zero]

end aux_sym_9833
