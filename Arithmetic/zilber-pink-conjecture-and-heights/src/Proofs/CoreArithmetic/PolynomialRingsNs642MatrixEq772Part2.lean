import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.PolynomialRingsNs642

variable {g : ℕ}

private theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  simpa [combinatoricsGraphDef_32] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem polynomial_rings_mem_lem_82 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(hL2 g).1, show combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℤ) = 1 by simp [combinatoricsGraphDef_32]]
  exact ((hL2 g).2.2.1 τ).1

private theorem polynomial_rings_mem_lem_578 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1

private theorem polynomial_rings_eq_lem_878 (hL2 : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, matrix_eq_lem_772]
  exact ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 δ).1

private theorem polynomial_rings_eq_lem_4328 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := by
  obtain ⟨hq, mvpoly_poly_submodule_exists_lem_6, h1, hα⟩ := hL2 g
  have hm : (-1 : AbelianHeightsNs14 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem polynomial_rings_eq_lem_7456 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hl : ConvexMeasureCellNs8 g M 𝒯)
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Over Γ M) {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) :
    abelian_heights_le_lem_94 Γ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) D) = abelian_heights_le_lem_94 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (polynomial_rings_eq_lem_878 hL2 γ s (hD hτ')).symm
    · let t : IsMultiplicativeSpectrumPoint g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [polynomial_rings_eq_lem_878 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticAction γ.1) (polynomial_rings_eq_lem_4328 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (artin_galois_exists_of_submodule_lem g M).one_mem, τ', hτ', (polynomial_rings_mem_lem_82 hL2 τ').symm⟩, rfl⟩

private theorem abs_exists_lem_272 (hL2 : ArtinGaloisNs94) {M : ℕ} (hst : (artin_galois_exists_of_submodule_lem g M).FiniteIndex)
    (hinv : ∀ W, Closed2 (artinGaloisDef_872 M) W → abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W = W) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))
    {W : Set (ArtinGaloisNs1088 g)} (hW : Closed2 (artinGaloisDef_872 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ absDef_314 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, (fun τ => arithmeticAction s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction s.1 (arithmeticAction (s⁻¹).1 τ) = τ
    rw [← polynomial_rings_eq_lem_878 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, polynomial_rings_mem_lem_82 hL2]
  have := hst
  refine (Set.finite_range fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => (fun τ => arithmeticAction q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
  refine ⟨(γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => polynomial_rings_eq_lem_878 hL2 γ s (hWs hτ)

private theorem polynomial_rings_iff_lem_408 (hL2 : ArtinGaloisNs94) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Over Γ M) (S' : Set (ArtinGaloisNs1088 g)) :
    WittSubspaceNs904 Γ S' ↔ ∃ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ S' = F.IsAbsExistsPred10 (fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, IsAbsExistsPred6 𝔥 ⊆ absDef_314 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩
    exact ⟨abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥), ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, (polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, coeff_ne_zero_of_val_lem, rfl⟩, rfl⟩
    exact ⟨𝔥, coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_7456 hL2 hl hΓ (hdom 𝔥)⟩

end MatrixLinearNs2372.PolynomialRingsNs642

theorem MatrixLinearNs2372.PolynomialRingsNs642.core_arithmetic_eq_lem_25510 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs32 → MatrixLinearNs2372.F.AbsStruct64 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.IsMatrixLinearIffPred44 → MatrixLinearNs2372.IsMatrixLinearEqPred1946 := by
  intro val_fld_5668 hL2 val_fld_4274 hA2 val_fld_2890 h_step_hyp_42964 h_le_hyp_3118 hN1 hN2 hQ h_eq_hyp_1492 h_step_hyp_14450 g M 𝒯 hl Γ hΓ hS0 h_step_hyp_45618
  obtain ⟨-, -, hfin, -, polynomial_rings_eq_lem_148, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have h_step_hyp_52980 : F.ArtinGaloisStruct628 (absDef_314 g) (artinGaloisDef_872 M : Set (ArtinGaloisNs1088 g → ℂ)) :=
    (h_le_hyp_3118 _ _ _ _ _ (val_fld_2890 g M 𝒯 hl)).1
  obtain ⟨h_step_hyp_33572, hsub, h_step_hyp_29746, h_lt_hyp_746, h_step_hyp_9158⟩ :=
    hQ (ArtinGaloisNs1088 g) (IsMultiplicativeSpectrumPoint g) (fun γ τ => arithmeticAction γ.1 τ) Γ (absDef_314 g) (artinGaloisDef_872 M) (forms Γ)
      (WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M)) (WittSubspaceNs904 Γ) h_step_hyp_52980
      (fun τ hτ => ⟨polynomial_rings_mem_lem_82 hL2 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 hL2 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨abs_exists_lem_272 hL2 hfin hinv Γ hW, fun γ _ => polynomial_rings_eq_lem_148 γ W hW⟩)
      (fun W => h_step_hyp_14450 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (h_eq_hyp_1492 g M 𝒯 hl).2.1 S hS γ)
      (polynomial_rings_iff_lem_408 hL2 hl hΓ) hS0
  have h_eq_hyp_8442 := (h_step_hyp_42964 g M 𝒯 hl).1
  refine ⟨⟨?_, h_lt_hyp_746.1, ?_, h_lt_hyp_746.2⟩, h_step_hyp_9158 h_step_hyp_45618,
    hN2 (ArtinGaloisNs1088 g) (absDef_314 g) (forms Γ) (WittSubspaceNs904 Γ) h_step_hyp_33572 h_lt_hyp_746 (h_step_hyp_9158 h_step_hyp_45618)⟩
  · intro τ hτ
    obtain ⟨h_step_hyp_32212, hws, -⟩ := (val_fld_4274 g τ).2.2.2 hτ
    have h := hsub _ (h_eq_hyp_8442 ⊥ τ h_step_hyp_32212).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction γ.1 τ} = abelian_heights_le_lem_94 Γ (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) {τ}) := by
      rw [polynomial_rings_eq_lem_7456 hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [abelian_heights_le_lem_94]
    rw [e]
    exact h
  · obtain ⟨τ₀, h_step_hyp_15398⟩ := (val_fld_5668 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, h_finrank_le_hyp_74⟩ := (val_fld_4274 g τ₀).2.2.2 h_step_hyp_15398
    obtain ⟨h_step_hyp_32212, h_step_hyp_37158, -⟩ := (val_fld_4274 g τ₀).2.1 𝔰 hadm
    obtain ⟨artin_galois_eq_lem_4258, hdim⟩ := h_eq_hyp_8442 𝔰 τ₀ h_step_hyp_32212
    have core_arithmetic_eq_lem_7230 : abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔰 τ₀) = absDef_314 g := by
      rw [← h_step_hyp_37158, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact polynomial_rings_mem_lem_578 hL2 γ hτ'
      · intro hτ
        exact ⟨1, (artin_galois_exists_of_submodule_lem g M).one_mem, τ, hτ, (polynomial_rings_mem_lem_82 hL2 τ).symm⟩
    rw [core_arithmetic_eq_lem_7230] at artin_galois_eq_lem_4258 hdim
    have h_le_hyp_68 : F.dim (absDef_314 g) (artinGaloisDef_872 M) (absDef_314 g) = g * (g + 1) / 2 := hdim.trans h_finrank_le_hyp_74
    have hg := ((hN1 _ _ _ h_step_hyp_52980).2.2.2.2 _ artin_galois_eq_lem_4258).1
    rw [h_le_hyp_68] at hg
    show IsGreatest (F.chains_2 (absDef_314 g) (forms Γ) (absDef_314 g)) _
    rw [h_step_hyp_29746]
    exact hg
