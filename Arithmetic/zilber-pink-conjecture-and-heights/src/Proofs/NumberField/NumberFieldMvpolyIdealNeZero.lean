module
public import Proofs.NumberField.NumberFieldMvpolyMatrix25

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem ring_hom_complex_ne_zero_of_mvpoly_lem {L σ : Type*} [Field L] (i : L →+* ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ Q ∈ I, Q ≠ 0 → Q.support.card = n → ∃ R ∈ I, R ≠ 0 ∧ R.support ⊆ Q.support ∧
      ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro Q hQ h_step_17208 hn
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h_step_17208)
  have hc : Q.coeff m ≠ 0 := mem_support_iff.mp hm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have h_step_36875 : Q' ∈ I := I.mul_mem_left _ hQ
  have hcoeff : ∀ k, Q'.coeff k = (Q.coeff m)⁻¹ * Q.coeff k := fun k => coeff_C_mul _ _ _
  have hsupp : Q'.support = Q.support := by
    ext k
    simp [mem_support_iff, hcoeff, hc]
  have hm1 : Q'.coeff m = 1 := by rw [hcoeff]; exact inv_mul_cancel₀ hc
  by_cases h : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → Q'.map (φ : ℂ →+* ℂ) = Q'
  · refine ⟨Q', h_step_36875, fun h0 => ?_, by rw [hsupp], h⟩
    rw [h0] at hm1
    simp at hm1
  · simp only [not_forall, exists_prop] at h
    obtain ⟨φ, hφ, aux_sym_8036⟩ := h
    set D := Q' - Q'.map (φ : ℂ →+* ℂ) with hD
    have h_step_26455 : D ∈ I := I.sub_mem h_step_36875 (hI φ hφ Q' h_step_36875)
    have hD0 : D ≠ 0 := sub_ne_zero.mpr (Ne.symm aux_sym_8036)
    have h_step_30864 : ∀ k, D.coeff k = Q'.coeff k - φ (Q'.coeff k) := fun k => by
      simp [hD, coeff_map]
    have h_step_24856 : D.support ⊆ Q.support.erase m := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        apply hk
        rw [h_step_30864, hm1, map_one, sub_self]
      · rw [← hsupp, mem_support_iff]
        intro h0
        apply hk
        rw [h_step_30864, h0, map_zero, sub_zero]
    have hlt : D.support.card < n :=
      hn ▸ lt_of_le_of_lt (Finset.card_le_card h_step_24856) (Finset.card_erase_lt_of_mem hm)
    obtain ⟨R, hRI, h_step_12408, hRs, h_step_33147⟩ := ih _ hlt D h_step_26455 hD0 rfl
    exact ⟨R, hRI, h_step_12408, hRs.trans (h_step_24856.trans (Finset.erase_subset _ _)), h_step_33147⟩

private theorem mvpoly_ideal_mem_of_number_field_lem (hfix : numberFieldRingHomComplexDef_4) {L σ : Type} [Field L]
    [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ)) {R : MvPolynomial σ ℂ}
    (hRI : R ∈ I) (hR : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R) :
    R ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  have hrange : R ∈ Set.range (MvPolynomial.map i) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨k, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    refine hfix L i _ fun φ hφ => ?_
    simpa [coeff_map] using congrArg (fun p : MvPolynomial σ ℂ => p.coeff k) (hR φ hφ)
  obtain ⟨q, rfl⟩ := hrange
  exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.mpr hRI)

private theorem mvpoly_ideal_eq_of_number_field_lem (hfix : numberFieldRingHomComplexDef_4) {L σ : Type}
    [Field L] [NumberField L] (i : L →+* ℂ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ P ∈ I, P.support.card = n →
      P ∈ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro P hP hn
  by_cases hP0 : P = 0
  · rw [hP0]
    exact Ideal.zero_mem _
  obtain ⟨R, hRI, h_step_12408, hRs, h_step_33147⟩ := ring_hom_complex_ne_zero_of_mvpoly_lem i I hI _ P hP hP0 rfl
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h_step_12408)
  have h_step_51115 : R.coeff m ≠ 0 := mem_support_iff.mp hm
  have h_step_45480 := mvpoly_ideal_mem_of_number_field_lem hfix i I hRI h_step_33147
  set P' := P - C (P.coeff m * (R.coeff m)⁻¹) * R with hP'
  have h_step_53320 : P' ∈ I := I.sub_mem hP (I.mul_mem_left _ hRI)
  have hcoe : ∀ k, P'.coeff k = P.coeff k - P.coeff m * (R.coeff m)⁻¹ * R.coeff k := fun k => by
    rw [hP', coeff_sub, coeff_C_mul]
  have h_step_12473 : P'.support ⊆ P.support.erase m := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_erase]
    constructor
    · rintro rfl
      apply hk
      rw [hcoe, mul_assoc, inv_mul_cancel₀ h_step_51115, mul_one, sub_self]
    · rw [mem_support_iff]
      intro h0
      apply hk
      have h_step_52766 : R.coeff k = 0 := by
        by_contra h'
        exact mem_support_iff.mp (hRs (mem_support_iff.mpr h')) h0
      rw [hcoe, h0, h_step_52766, mul_zero, sub_zero]
  have hlt : P'.support.card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card h_step_12473) (Finset.card_erase_lt_of_mem (hRs hm))
  have h_step_19232 := ih _ hlt P' h_step_53320 rfl
  have hsum : P = P' + C (P.coeff m * (R.coeff m)⁻¹) * R := by
    rw [hP', sub_add_cancel]
  rw [hsum]
  exact Ideal.add_mem _ h_step_19232 (Ideal.mul_mem_left _ _ h_step_45480)

theorem aux_lem_25893 : auxDef_2085 := by
  intro hfix L _ _ i ι _ I hI P hP
  exact mvpoly_ideal_eq_of_number_field_lem hfix i I hI _ P hP rfl

end aux_sym_5167.aux_sym_6953
