module
public import Proofs.PolynomialRings.AbelianHeightsMatrixExistsPred48

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_92 {L σ : Type*} [Field L] (i : L →+* ℂ)
    (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) (n : ℕ) :
    ∀ Q ∈ I, Q ≠ 0 → Q.support.card = n → ∃ R ∈ I, R ≠ 0 ∧ R.support ⊆ Q.support ∧
      ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → R.map (φ : ℂ →+* ℂ) = R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  classical
  intro Q hQ h_ne_zero_hyp_604 hn
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h_ne_zero_hyp_604)
  have hc : Q.coeff m ≠ 0 := mem_support_iff.mp hm
  set Q' := C (Q.coeff m)⁻¹ * Q with hQ'
  have h_mem_hyp_2846 : Q' ∈ I := I.mul_mem_left _ hQ
  have hcoeff : ∀ k, Q'.coeff k = (Q.coeff m)⁻¹ * Q.coeff k := fun k => coeff_C_mul _ _ _
  have hsupp : Q'.support = Q.support := by
    ext k
    simp [mem_support_iff, hcoeff, hc]
  have hm1 : Q'.coeff m = 1 := by rw [hcoeff]; exact inv_mul_cancel₀ hc
  by_cases h : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → Q'.map (φ : ℂ →+* ℂ) = Q'
  · refine ⟨Q', h_mem_hyp_2846, fun h0 => ?_, by rw [hsupp], h⟩
    rw [h0] at hm1
    simp at hm1
  · simp only [not_forall, exists_prop] at h
    obtain ⟨φ, hφ, coeff_ne_zero_of_val_lem⟩ := h
    set D := Q' - Q'.map (φ : ℂ →+* ℂ) with hD
    have h_eq_hyp_4562 : D ∈ I := I.sub_mem h_mem_hyp_2846 (hI φ hφ Q' h_mem_hyp_2846)
    have hD0 : D ≠ 0 := sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem)
    have h_exists_hyp_264 : ∀ k, D.coeff k = Q'.coeff k - φ (Q'.coeff k) := fun k => by
      simp [hD, coeff_map]
    have h_supp_subset_hyp_10 : D.support ⊆ Q.support.erase m := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      constructor
      · rintro rfl
        apply hk
        rw [h_exists_hyp_264, hm1, map_one, sub_self]
      · rw [← hsupp, mem_support_iff]
        intro h0
        apply hk
        rw [h_exists_hyp_264, h0, map_zero, sub_zero]
    have hlt : D.support.card < n :=
      hn ▸ lt_of_le_of_lt (Finset.card_le_card h_supp_subset_hyp_10) (Finset.card_erase_lt_of_mem hm)
    obtain ⟨R, hRI, h_step_hyp_14068, hRs, h_step_hyp_37550⟩ := ih _ hlt D h_eq_hyp_4562 hD0 rfl
    exact ⟨R, hRI, h_step_hyp_14068, hRs.trans (h_supp_subset_hyp_10.trans (Finset.erase_subset _ _)), h_step_hyp_37550⟩

private theorem mvpoly_poly_ideal_mem_lem_52 (hfix : PolynomialRingsStruct94) {L σ : Type} [Field L]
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

private theorem mvpoly_poly_ideal_mem_lem_20 (hfix : PolynomialRingsStruct94) {L σ : Type}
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
  obtain ⟨R, hRI, h_step_hyp_14068, hRs, h_step_hyp_37550⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_92 i I hI _ P hP hP0 rfl
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp h_step_hyp_14068)
  have h_le_hyp_14146 : R.coeff m ≠ 0 := mem_support_iff.mp hm
  have h_eq_hyp_7892 := mvpoly_poly_ideal_mem_lem_52 hfix i I hRI h_step_hyp_37550
  set P' := P - C (P.coeff m * (R.coeff m)⁻¹) * R with hP'
  have h_mem_hyp_4146 : P' ∈ I := I.sub_mem hP (I.mul_mem_left _ hRI)
  have hcoe : ∀ k, P'.coeff k = P.coeff k - P.coeff m * (R.coeff m)⁻¹ * R.coeff k := fun k => by
    rw [hP', coeff_sub, coeff_C_mul]
  have h_supp_subset_hyp_2 : P'.support ⊆ P.support.erase m := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_erase]
    constructor
    · rintro rfl
      apply hk
      rw [hcoe, mul_assoc, inv_mul_cancel₀ h_le_hyp_14146, mul_one, sub_self]
    · rw [mem_support_iff]
      intro h0
      apply hk
      have h_mem_hyp_4110 : R.coeff k = 0 := by
        by_contra h'
        exact mem_support_iff.mp (hRs (mem_support_iff.mpr h')) h0
      rw [hcoe, h0, h_mem_hyp_4110, mul_zero, sub_zero]
  have hlt : P'.support.card < n :=
    hn ▸ lt_of_le_of_lt (Finset.card_le_card h_supp_subset_hyp_2) (Finset.card_erase_lt_of_mem (hRs hm))
  have h_eq_hyp_3390 := ih _ hlt P' h_mem_hyp_4146 rfl
  have hsum : P = P' + C (P.coeff m * (R.coeff m)⁻¹) * R := by
    rw [hP', sub_add_cancel]
  rw [hsum]
  exact Ideal.add_mem _ h_eq_hyp_3390 (Ideal.mul_mem_left _ _ h_eq_hyp_7892)

theorem polynomial_rings_eq_lem_5820 : IsPolynomialRingsEqPred198 := by
  intro hfix L _ _ i ι _ I hI P hP
  exact mvpoly_poly_ideal_mem_lem_20 hfix i I hI _ P hP rfl

end Arithmetic2.AbelianHeights
