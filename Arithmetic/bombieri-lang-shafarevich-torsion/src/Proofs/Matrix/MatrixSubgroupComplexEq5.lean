import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.AuxNs2023

variable {g : ℕ}

private theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  simpa [aux_sym_345] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem aux_eq_lem_2299 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(hL2 g).1, show aux_sym_345 ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 by simp [aux_sym_345]]
  exact ((hL2 g).2.2.1 τ).1

private theorem aux_sym_9938 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).1

private theorem aux_eq_lem_2185 (hL2 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, aux_sym_2869]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ (aux_sym_2720 δ).1

private theorem aux_eq_lem_9749 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := by
  obtain ⟨hq, aux_sym_2720, h1, hα⟩ := hL2 g
  have hm : (-1 : AuxNs196 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem eq_of_subgroup_finset_lem_3 (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hl : AuxNs5727 g M 𝒯)
    {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Over Γ M) {D : Set (aux_sym_3628 g)} (hD : D ⊆ aux_sym_5808 g) :
    aux_sym_1032 Γ (aux_sym_1032 (aux_sym_472 g M) D) = aux_sym_1032 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.aux_sym_6874 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (aux_eq_lem_2185 hL2 γ s (hD hτ')).symm
    · let t : aux_sym_5458 g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [aux_eq_lem_2185 hL2 γ t (hD hτ')]
      exact congrArg (aux_sym_47 γ.1) (aux_eq_lem_9749 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (aux_sym_472 g M).one_mem, τ', hτ', (aux_eq_lem_2299 hL2 τ').symm⟩, rfl⟩

private theorem eq_of_subgroup_lem_24 (hL2 : AuxNs459) {M : ℕ} (hst : (aux_sym_472 g M).FiniteIndex)
    (hinv : ∀ W, aux_sym_223 (complexDef_327 M) W → aux_sym_1032 (aux_sym_472 g M) W = W) (Γ : Subgroup (aux_sym_5458 g))
    {W : Set (aux_sym_3628 g)} (hW : aux_sym_223 (complexDef_327 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => aux_sym_47 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ aux_sym_5808 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ aux_sym_472 g M, (fun τ => aux_sym_47 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨aux_sym_47 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show aux_sym_47 s.1 (aux_sym_47 (s⁻¹).1 τ) = τ
    rw [← aux_eq_lem_2185 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, aux_eq_lem_2299 hL2]
  have := hst
  refine (Set.finite_range fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => (fun τ => aux_sym_47 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (aux_sym_472 g M) γ
  refine ⟨(γ : aux_sym_5458 g ⧸ aux_sym_472 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => aux_eq_lem_2185 hL2 γ s (hWs hτ)

private theorem iff_of_subgroup_finset_lem (hL2 : AuxNs459) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} (hΓ : Over Γ M) (S' : Set (aux_sym_3628 g)) :
    AuxNs5216 Γ S' ↔ ∃ S, AuxNs5216 (aux_sym_472 g M) S ∧ S' = F.aux_decl_279 (fun (γ : aux_sym_5458 g) τ => aux_sym_47 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, aux_sym_108 𝔥 ⊆ aux_sym_5808 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, aux_sym_8036, rfl⟩
    exact ⟨aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥), ⟨𝔥, aux_sym_8036, rfl⟩, (eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, aux_sym_8036, rfl⟩, rfl⟩
    exact ⟨𝔥, aux_sym_8036, eq_of_subgroup_finset_lem_3 hL2 hl hΓ (hdom 𝔥)⟩

end aux_sym_9078.AuxNs2023

theorem aux_sym_9078.AuxNs2023.aux_lem_33089 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs197 → aux_sym_9078.F.subgroupComplexDef_8 → aux_sym_9078.auxDef_4846 → aux_sym_9078.subgroupDef_25 → aux_sym_9078.subgroupDef_58 := by
  intro aux_sym_9303 hL2 aux_sym_7102 hA2 aux_sym_4840 h_step_37956 h_step_11496 hN1 hN2 hQ h_step_8688 h_step_12738 g M 𝒯 hl Γ hΓ hS0 h_step_40270
  obtain ⟨-, -, hfin, -, aux_sym_446, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have h_step_46910 : F.AuxStruct322 (aux_sym_5808 g) (complexDef_327 M : Set (aux_sym_3628 g → ℂ)) :=
    (h_step_11496 _ _ _ _ _ (aux_sym_4840 g M 𝒯 hl)).1
  obtain ⟨h_step_29559, hsub, h_step_26287, h_step_18775, h_step_8054⟩ :=
    hQ (aux_sym_3628 g) (aux_sym_5458 g) (fun γ τ => aux_sym_47 γ.1 τ) Γ (aux_sym_5808 g) (complexDef_327 M) (aux_sym_4531 Γ)
      (AuxNs5216 (aux_sym_472 g M)) (AuxNs5216 Γ) h_step_46910
      (fun τ hτ => ⟨aux_eq_lem_2299 hL2 τ, fun γ _ => ⟨aux_sym_9938 hL2 γ hτ, fun δ _ => aux_eq_lem_2185 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨eq_of_subgroup_lem_24 hL2 hfin hinv Γ hW, fun γ _ => aux_sym_446 γ W hW⟩)
      (fun W => h_step_12738 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (h_step_8688 g M 𝒯 hl).2.1 S hS γ)
      (iff_of_subgroup_finset_lem hL2 hl hΓ) hS0
  have h_step_48283 := (h_step_37956 g M 𝒯 hl).1
  refine ⟨⟨?_, h_step_18775.1, ?_, h_step_18775.2⟩, h_step_8054 h_step_40270,
    hN2 (aux_sym_3628 g) (aux_sym_5808 g) (aux_sym_4531 Γ) (AuxNs5216 Γ) h_step_29559 h_step_18775 (h_step_8054 h_step_40270)⟩
  · intro τ hτ
    obtain ⟨h_step_28412, hws, -⟩ := (aux_sym_7102 g τ).2.2.2 hτ
    have h := hsub _ (h_step_48283 ⊥ τ h_step_28412).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = aux_sym_47 γ.1 τ} = aux_sym_1032 Γ (aux_sym_1032 (aux_sym_472 g M) {τ}) := by
      rw [eq_of_subgroup_finset_lem_3 hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [aux_sym_1032]
    rw [e]
    exact h
  · obtain ⟨τ₀, h_step_13602⟩ := (aux_sym_9303 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, h_step_23904⟩ := (aux_sym_7102 g τ₀).2.2.2 h_step_13602
    obtain ⟨h_step_28412, h_step_32811, -⟩ := (aux_sym_7102 g τ₀).2.1 𝔰 hadm
    obtain ⟨aux_sym_4750, hdim⟩ := h_step_48283 𝔰 τ₀ h_step_28412
    have aux_sym_3246 : aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔰 τ₀) = aux_sym_5808 g := by
      rw [← h_step_32811, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact aux_sym_9938 hL2 γ hτ'
      · intro hτ
        exact ⟨1, (aux_sym_472 g M).one_mem, τ, hτ, (aux_eq_lem_2299 hL2 τ).symm⟩
    rw [aux_sym_3246] at aux_sym_4750 hdim
    have h_step_302 : F.dim (aux_sym_5808 g) (complexDef_327 M) (aux_sym_5808 g) = g * (g + 1) / 2 := hdim.trans h_step_23904
    have hg := ((hN1 _ _ _ h_step_46910).2.2.2.2 _ aux_sym_4750).1
    rw [h_step_302] at hg
    show IsGreatest (F.aux_decl_20 (aux_sym_5808 g) (aux_sym_4531 Γ) (aux_sym_5808 g)) _
    rw [h_step_26287]
    exact hg
