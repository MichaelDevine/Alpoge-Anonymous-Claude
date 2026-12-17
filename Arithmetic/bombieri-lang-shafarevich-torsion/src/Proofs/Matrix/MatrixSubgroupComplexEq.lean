import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs2023

variable {g : ℕ}

private theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem aux_sym_9938 (hL : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 δ.1 τ ∈ aux_sym_5808 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem aux_sym_2966 (hL : AuxNs459) (δ ε : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 ε.1 (aux_sym_47 δ.1 τ) = aux_sym_47 (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => complexDef_601 α τ) (aux_sym_2869 ε.1 δ.1).symm

private theorem aux_eq_lem_11418 (hL : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 δ⁻¹.1 (aux_sym_47 δ.1 τ) = τ := by
  rw [aux_sym_2966 hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : aux_sym_345 ((1 : aux_sym_5458 g).1) = 1 :=
    show (1 : AuxNs196 g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem aux_eq_lem_444 (hL : AuxNs459) (δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 δ.1 (aux_sym_47 δ⁻¹.1 τ) = τ := by
  simpa using aux_eq_lem_11418 hL δ⁻¹ hτ

private theorem aux_subset_lem_55 (hL : AuxNs459) (δ : aux_sym_5458 g) {S : Set (aux_sym_3628 g)} (hS : S ⊆ aux_sym_5808 g) :
    aux_sym_47 δ.1 '' S ⊆ aux_sym_5808 g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact aux_sym_9938 hL δ (hS hσ)

private theorem aux_eq_lem_717 (hL : AuxNs459) (δ : aux_sym_5458 g) {S : Set (aux_sym_3628 g)} (hS : S ⊆ aux_sym_5808 g) :
    aux_sym_47 δ⁻¹.1 '' (aux_sym_47 δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [aux_eq_lem_11418 hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, aux_eq_lem_11418 hL δ (hS hτ)⟩

private theorem aux_eq_lem_11852 (hL : AuxNs459) (δ : aux_sym_5458 g) {S : Set (aux_sym_3628 g)} (hS : S ⊆ aux_sym_5808 g) :
    aux_sym_47 δ.1 '' (aux_sym_47 δ⁻¹.1 '' S) = S := by
  simpa using aux_eq_lem_717 hL δ⁻¹ hS

private theorem aux_subset_lem_65 {𝓕 : Set (aux_sym_3628 g → ℂ)} {W : Set (aux_sym_3628 g)} (h : aux_sym_223 𝓕 W) :
    W ⊆ aux_sym_5808 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem subset_of_subgroup_lem (hL : AuxNs459) {Γ : Subgroup (aux_sym_5458 g)} {S : Set (aux_sym_3628 g)} (h : AuxNs5216 Γ S) :
    S ⊆ aux_sym_5808 g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact aux_sym_9938 hL γ hτ.1

section
variable {M : ℕ} (hL : AuxNs459)
  (hA : ∀ (γ : aux_sym_5458 g) W, aux_sym_223 (complexDef_327 M) W → aux_sym_223 (complexDef_327 M) (aux_sym_47 γ.1 '' W))
include hL hA

private theorem aux_lem_12374 (δ : aux_sym_5458 g) {W : Set (aux_sym_3628 g)} (hW : auxDef_14139 (complexDef_327 M) W) :
    auxDef_14139 (complexDef_327 M) (aux_sym_47 δ.1 '' W) := by
  obtain ⟨hc, aux_sym_8036, hirr⟩ := hW
  refine ⟨hA δ W hc, aux_sym_8036.image _, fun A B h_step_30459 hBc hsub => ?_⟩
  have hWs := aux_subset_lem_65 hc
  have hcov : W ⊆ aux_sym_47 δ⁻¹.1 '' A ∪ aux_sym_47 δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, aux_eq_lem_11418 hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, aux_eq_lem_11418 hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ h_step_30459) (hA _ _ hBc) hcov with h | h
  · left
    calc aux_sym_47 δ.1 '' W ⊆ aux_sym_47 δ.1 '' (aux_sym_47 δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := aux_eq_lem_11852 hL δ (aux_subset_lem_65 h_step_30459)
  · right
    calc aux_sym_47 δ.1 '' W ⊆ aux_sym_47 δ.1 '' (aux_sym_47 δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := aux_eq_lem_11852 hL δ (aux_subset_lem_65 hBc)

private theorem aux_subset_lem_211 (δ : aux_sym_5458 g) {W : Set (aux_sym_3628 g)} (hW : W ⊆ aux_sym_5808 g) :
    aux_decl_20 (complexDef_327 M) W ⊆ aux_decl_20 (complexDef_327 M) (aux_sym_47 δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => aux_sym_47 δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨aux_lem_12374 hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ aux_sym_5808 g := fun k => (hsub k).2.trans hW
  show aux_sym_47 δ.1 '' c i < aux_sym_47 δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← aux_eq_lem_717 hL δ (hs i), heq, aux_eq_lem_717 hL δ (hs j)]

private theorem aux_eq_lem_4375 (δ : aux_sym_5458 g) {W : Set (aux_sym_3628 g)} (hW : W ⊆ aux_sym_5808 g) :
    dim (complexDef_327 M) (aux_sym_47 δ.1 '' W) = dim (complexDef_327 M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (aux_subset_lem_211 hL hA δ hW)
  calc aux_decl_20 (complexDef_327 M) (aux_sym_47 δ.1 '' W)
      ⊆ aux_decl_20 (complexDef_327 M) (aux_sym_47 δ⁻¹.1 '' (aux_sym_47 δ.1 '' W)) :=
        aux_subset_lem_211 hL hA δ⁻¹ (aux_subset_lem_55 hL δ hW)
    _ = aux_decl_20 (complexDef_327 M) W := by rw [aux_eq_lem_717 hL δ hW]

private theorem aux_eq_lem_9194
    (hs : ∀ S, AuxNs5216 (aux_sym_472 g M) S → ∀ γ : aux_sym_5458 g, AuxNs5216 (aux_sym_472 g M) (aux_sym_47 γ.1 '' S))
    (hl : ∀ p ∈ aux_sym_5808 g, IsLeast {S | AuxNs5216 (aux_sym_472 g M) S ∧ p ∈ S} (aux_sym_3023 M p))
    (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    dim (complexDef_327 M) (aux_sym_3023 M (aux_sym_47 γ.1 τ)) = dim (complexDef_327 M) (aux_sym_3023 M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (aux_sym_9938 hL γ hτ)
  have heq : aux_sym_3023 M (aux_sym_47 γ.1 τ) = aux_sym_47 γ.1 '' aux_sym_3023 M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : aux_sym_3023 M τ ⊆ aux_sym_47 γ⁻¹.1 '' aux_sym_3023 M (aux_sym_47 γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, aux_eq_lem_11418 hL γ hτ⟩
    calc aux_sym_47 γ.1 '' aux_sym_3023 M τ ⊆ aux_sym_47 γ.1 '' (aux_sym_47 γ⁻¹.1 '' aux_sym_3023 M (aux_sym_47 γ.1 τ)) := Set.image_mono hsub
      _ = aux_sym_3023 M (aux_sym_47 γ.1 τ) := aux_eq_lem_11852 hL γ (subset_of_subgroup_lem hL h2.1.1)
  rw [heq, aux_eq_lem_4375 hL hA γ (subset_of_subgroup_lem hL h1.1.1)]

end

end aux_sym_9078.AuxNs2023

open aux_sym_9078 aux_sym_9078.AuxNs2023

theorem aux_sym_9078.AuxNs2023.aux_decl_736 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_10 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_6445 := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp aux_sym_5952
  obtain ⟨-, -, -, -, aux_sym_446, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, aux_sym_2720⟩ := hT g M 𝒯 hl
  have h_step_26215 := fun q hq => (aux_sym_2720 q hq).1
  obtain ⟨W', hW', h_step_51439, h_step_17693, hdim, h_step_40805⟩ := aux_sym_5952
  have h_step_6062 : W' ⊆ aux_sym_5808 g := aux_subset_lem_65 hW'.1
  have h_step_2336 : dim (complexDef_327 M) (aux_sym_47 γ⁻¹.1 '' W') = dim (complexDef_327 M) W' := aux_eq_lem_4375 hL aux_sym_446 γ⁻¹ h_step_6062
  refine ⟨aux_sym_47 γ⁻¹.1 '' W', aux_lem_12374 hL aux_sym_446 γ⁻¹ hW', ⟨_, h_step_51439, aux_eq_lem_11418 hL γ hp⟩, ?_,
    hdim.trans_eq h_step_2336.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, aux_sym_6589, rfl⟩ := h_step_17693 hτ'
    rwa [aux_eq_lem_11418 hL γ (hV aux_sym_6589)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := aux_sym_9938 hL γ⁻¹ (h_step_6062 hτ')
    calc dim (complexDef_327 M) (aux_sym_3023 M (aux_sym_47 γ⁻¹.1 τ')) = dim (complexDef_327 M) (aux_sym_3023 M τ') := by
          rw [← aux_eq_lem_9194 hL aux_sym_446 hs h_step_26215 γ hτ, aux_eq_lem_444 hL γ (h_step_6062 hτ')]
      _ ≤ dim (complexDef_327 M) (aux_sym_3023 M (aux_sym_47 γ.1 p)) + dim (complexDef_327 M) W' := h_step_40805 τ' hτ'
      _ = dim (complexDef_327 M) (aux_sym_3023 M p) + dim (complexDef_327 M) (aux_sym_47 γ⁻¹.1 '' W') := by
          rw [aux_eq_lem_9194 hL aux_sym_446 hs h_step_26215 γ hp, h_step_2336]
