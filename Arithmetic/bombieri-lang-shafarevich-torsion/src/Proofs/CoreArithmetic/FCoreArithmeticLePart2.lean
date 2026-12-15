import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {PolynomialRingsNs272 : Set A → Prop}

private theorem core_arithmetic_le_lem_1084 {W T : Set A} (hT : PolynomialRingsNs272 T) (h_norm_le_hyp_174 : W ⊆ T) :
    defect X 𝓕 PolynomialRingsNs272 W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold defect
  have h : sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_norm_le_hyp_174, rfl⟩
  omega

private theorem core_arithmetic_exists_of_abs_lem_4
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (h_eq_hyp_4524 : ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    ∃ T, PolynomialRingsNs272 T ∧ W ⊆ T ∧ (∀ T', PolynomialRingsNs272 T' → W ⊆ T' → T ⊆ T') ∧
      defect X 𝓕 PolynomialRingsNs272 W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, h_norm_le_hyp_174⟩, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := h_eq_hyp_4524 W hW
  refine ⟨T, hT, h_norm_le_hyp_174, fun T' h₁ h₂ => polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨h₁, h₂⟩, ?_⟩
  unfold defect
  have coeff_ne_zero_of_val_lem : ({n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_norm_le_hyp_174, rfl⟩
  obtain ⟨S, hS, h_step_hyp_20798, hSn⟩ := Nat.sInf_mem coeff_ne_zero_of_val_lem
  have h₁ : sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_norm_le_hyp_174, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (polynomial_rings_le_of_mvpoly_poly_lem_152 ⟨hS, h_step_hyp_20798⟩)
  have h₃ : sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem core_arithmetic_eq_lem_12804 : WittSubspaceWeightNs10 → ArtinGaloisNs32 := by
  intro h1 A X 𝓕 PolynomialRingsNs272 hN hS0 h_step_hyp_45618 S V hS hV h_le_hyp_5670
  obtain ⟨-, -, -, hmono, artin_galois_eq_lem_4258⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', Subvariety X 𝓕 W → Subvariety X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (artin_galois_eq_lem_4258 W hW).2 W' hW' h
  refine ⟨{Q | Optimal X 𝓕 PolynomialRingsNs272 V Q ∧ Atypical X 𝓕 PolynomialRingsNs272 S V Q},
    (h_step_hyp_45618 V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, h_step_hyp_60746, hdim⟩
  have hW : Subvariety X 𝓕 W := h_step_hyp_60746.prop.1
  have hWV : W ⊆ V := fun x hx => (h_step_hyp_60746.prop.2 hx).1
  have h_norm_le_hyp_174 : W ⊆ T := fun x hx => (h_step_hyp_60746.prop.2 hx).2
  have h_lt_hyp_1472 : defect X 𝓕 PolynomialRingsNs272 W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := core_arithmetic_le_lem_1084 (X := X) (𝓕 := 𝓕) hT h_norm_le_hyp_174
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    defect X 𝓕 PolynomialRingsNs272 W' ≤ defect X 𝓕 PolynomialRingsNs272 W ∧ dim X 𝓕 W' = d}
  have h_finrank_ne_zero_hyp_2 : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_step_hyp_17098 : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, h_step_hyp_19998, -, rfl⟩
    exact hmono _ _ h_step_hyp_19998⟩
  obtain ⟨U, hU, hWU, hUV, h_step_hyp_58548, hdU⟩ := Nat.sSup_mem h_finrank_ne_zero_hyp_2 h_step_hyp_17098
  have h_step_hyp_51478 : Optimal X 𝓕 PolynomialRingsNs272 V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_step_hyp_7064 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_step_hyp_7064, hcon.trans h_step_hyp_58548, rfl⟩
    have h₁ := le_csSup h_step_hyp_17098 hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_eq_hyp_4524, h_step_hyp_61450⟩ := core_arithmetic_exists_of_abs_lem_4 hmono hS0.2 hU
  refine ⟨U, ⟨h_step_hyp_51478, T', hT', h_eq_hyp_4524 S hS (hUV.trans h_le_hyp_5670),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_step_hyp_46972⟩ hUY
    by_contra h_eq_hyp_98
    have hss : U ⊂ Y := ⟨hUY, h_eq_hyp_98⟩
    have h₁ := h_step_hyp_51478.2.2 Y hY hss (h_step_hyp_46972.trans Set.inter_subset_left)
    have h₂ := core_arithmetic_le_lem_1084 (X := X) (𝓕 := 𝓕) hT'
      (h_step_hyp_46972.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end MatrixLinearNs2372.F
