import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.PolynomialRingsNs642

variable {g : ℕ}

private theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem polynomial_rings_mem_lem_578 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction δ.1 τ ∈ absDef_314 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem core_arithmetic_eq_lem_6568 (hL : ArtinGaloisNs94) (δ ε : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction ε.1 (arithmeticAction δ.1 τ) = arithmeticAction (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => artinGaloisDef_1512 α τ) (matrix_eq_lem_772 ε.1 δ.1).symm

private theorem core_arithmetic_eq_lem_17706 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction δ⁻¹.1 (arithmeticAction δ.1 τ) = τ := by
  rw [core_arithmetic_eq_lem_6568 hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : combinatoricsGraphDef_32 ((1 : IsMultiplicativeSpectrumPoint g).1) = 1 :=
    show (1 : AbelianHeightsNs14 g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem core_arithmetic_eq_lem_540 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction δ.1 (arithmeticAction δ⁻¹.1 τ) = τ := by
  simpa using core_arithmetic_eq_lem_17706 hL δ⁻¹ hτ

private theorem core_arithmetic_subset_lem_22 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {S : Set (ArtinGaloisNs1088 g)} (hS : S ⊆ absDef_314 g) :
    arithmeticAction δ.1 '' S ⊆ absDef_314 g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact polynomial_rings_mem_lem_578 hL δ (hS hσ)

private theorem core_arithmetic_eq_lem_952 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {S : Set (ArtinGaloisNs1088 g)} (hS : S ⊆ absDef_314 g) :
    arithmeticAction δ⁻¹.1 '' (arithmeticAction δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [core_arithmetic_eq_lem_17706 hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, core_arithmetic_eq_lem_17706 hL δ (hS hτ)⟩

private theorem core_arithmetic_eq_lem_18306 (hL : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {S : Set (ArtinGaloisNs1088 g)} (hS : S ⊆ absDef_314 g) :
    arithmeticAction δ.1 '' (arithmeticAction δ⁻¹.1 '' S) = S := by
  simpa using core_arithmetic_eq_lem_952 hL δ⁻¹ hS

private theorem core_arithmetic_subset_lem_24 {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} {W : Set (ArtinGaloisNs1088 g)} (h : Closed2 𝓕 W) :
    W ⊆ absDef_314 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem core_arithmetic_subset_lem_20 (hL : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {S : Set (ArtinGaloisNs1088 g)} (h : WittSubspaceNs904 Γ S) :
    S ⊆ absDef_314 g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact polynomial_rings_mem_lem_578 hL γ hτ.1

section
variable {M : ℕ} (hL : ArtinGaloisNs94)
  (hA : ∀ (γ : IsMultiplicativeSpectrumPoint g) W, Closed2 (artinGaloisDef_872 M) W → Closed2 (artinGaloisDef_872 M) (arithmeticAction γ.1 '' W))
include hL hA

private theorem core_arithmetic_prop_lem_1472 (δ : IsMultiplicativeSpectrumPoint g) {W : Set (ArtinGaloisNs1088 g)} (hW : Subvariety (artinGaloisDef_872 M) W) :
    Subvariety (artinGaloisDef_872 M) (arithmeticAction δ.1 '' W) := by
  obtain ⟨hc, coeff_ne_zero_of_val_lem, hirr⟩ := hW
  refine ⟨hA δ W hc, coeff_ne_zero_of_val_lem.image _, fun A B h_step_hyp_34548 hBc hsub => ?_⟩
  have hWs := core_arithmetic_subset_lem_24 hc
  have hcov : W ⊆ arithmeticAction δ⁻¹.1 '' A ∪ arithmeticAction δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, core_arithmetic_eq_lem_17706 hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, core_arithmetic_eq_lem_17706 hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ h_step_hyp_34548) (hA _ _ hBc) hcov with h | h
  · left
    calc arithmeticAction δ.1 '' W ⊆ arithmeticAction δ.1 '' (arithmeticAction δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := core_arithmetic_eq_lem_18306 hL δ (core_arithmetic_subset_lem_24 h_step_hyp_34548)
  · right
    calc arithmeticAction δ.1 '' W ⊆ arithmeticAction δ.1 '' (arithmeticAction δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := core_arithmetic_eq_lem_18306 hL δ (core_arithmetic_subset_lem_24 hBc)

private theorem core_arithmetic_subset_lem_62 (δ : IsMultiplicativeSpectrumPoint g) {W : Set (ArtinGaloisNs1088 g)} (hW : W ⊆ absDef_314 g) :
    chains_2 (artinGaloisDef_872 M) W ⊆ chains_2 (artinGaloisDef_872 M) (arithmeticAction δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => arithmeticAction δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨core_arithmetic_prop_lem_1472 hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ absDef_314 g := fun k => (hsub k).2.trans hW
  show arithmeticAction δ.1 '' c i < arithmeticAction δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← core_arithmetic_eq_lem_952 hL δ (hs i), heq, core_arithmetic_eq_lem_952 hL δ (hs j)]

private theorem core_arithmetic_eq_lem_6694 (δ : IsMultiplicativeSpectrumPoint g) {W : Set (ArtinGaloisNs1088 g)} (hW : W ⊆ absDef_314 g) :
    dim (artinGaloisDef_872 M) (arithmeticAction δ.1 '' W) = dim (artinGaloisDef_872 M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (core_arithmetic_subset_lem_62 hL hA δ hW)
  calc chains_2 (artinGaloisDef_872 M) (arithmeticAction δ.1 '' W)
      ⊆ chains_2 (artinGaloisDef_872 M) (arithmeticAction δ⁻¹.1 '' (arithmeticAction δ.1 '' W)) :=
        core_arithmetic_subset_lem_62 hL hA δ⁻¹ (core_arithmetic_subset_lem_22 hL δ hW)
    _ = chains_2 (artinGaloisDef_872 M) W := by rw [core_arithmetic_eq_lem_952 hL δ hW]

private theorem core_arithmetic_eq_of_abs_lem_38
    (hs : ∀ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S → ∀ γ : IsMultiplicativeSpectrumPoint g, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) (arithmeticAction γ.1 '' S))
    (hl : ∀ p ∈ absDef_314 g, IsLeast {S | WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ p ∈ S} (matrixLinearDef_428 M p))
    (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    dim (artinGaloisDef_872 M) (matrixLinearDef_428 M (arithmeticAction γ.1 τ)) = dim (artinGaloisDef_872 M) (matrixLinearDef_428 M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (polynomial_rings_mem_lem_578 hL γ hτ)
  have heq : matrixLinearDef_428 M (arithmeticAction γ.1 τ) = arithmeticAction γ.1 '' matrixLinearDef_428 M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : matrixLinearDef_428 M τ ⊆ arithmeticAction γ⁻¹.1 '' matrixLinearDef_428 M (arithmeticAction γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, core_arithmetic_eq_lem_17706 hL γ hτ⟩
    calc arithmeticAction γ.1 '' matrixLinearDef_428 M τ ⊆ arithmeticAction γ.1 '' (arithmeticAction γ⁻¹.1 '' matrixLinearDef_428 M (arithmeticAction γ.1 τ)) := Set.image_mono hsub
      _ = matrixLinearDef_428 M (arithmeticAction γ.1 τ) := core_arithmetic_eq_lem_18306 hL γ (core_arithmetic_subset_lem_20 hL h2.1.1)
  rw [heq, core_arithmetic_eq_lem_6694 hL hA γ (core_arithmetic_subset_lem_20 hL h1.1.1)]

end

end MatrixLinearNs2372.PolynomialRingsNs642

open MatrixLinearNs2372 MatrixLinearNs2372.PolynomialRingsNs642

theorem MatrixLinearNs2372.PolynomialRingsNs642.core_arithmetic_eq_lem_13350 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.F.ArtinGaloisNs3102 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.PolynomialRingsNs1402 := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp matrix_eq_zero_lem_168
  obtain ⟨-, -, -, -, polynomial_rings_eq_lem_148, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, mvpoly_poly_submodule_exists_lem_6⟩ := hT g M 𝒯 hl
  have h_eq_hyp_4524 := fun q hq => (mvpoly_poly_submodule_exists_lem_6 q hq).1
  obtain ⟨W', hW', h_step_hyp_58134, h_step_hyp_19998, hdim, h_step_hyp_46212⟩ := matrix_eq_zero_lem_168
  have h_subset_hyp_32 : W' ⊆ absDef_314 g := core_arithmetic_subset_lem_24 hW'.1
  have h_step_hyp_2704 : dim (artinGaloisDef_872 M) (arithmeticAction γ⁻¹.1 '' W') = dim (artinGaloisDef_872 M) W' := core_arithmetic_eq_lem_6694 hL polynomial_rings_eq_lem_148 γ⁻¹ h_subset_hyp_32
  refine ⟨arithmeticAction γ⁻¹.1 '' W', core_arithmetic_prop_lem_1472 hL polynomial_rings_eq_lem_148 γ⁻¹ hW', ⟨_, h_step_hyp_58134, core_arithmetic_eq_lem_17706 hL γ hp⟩, ?_,
    hdim.trans_eq h_step_hyp_2704.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := h_step_hyp_19998 hτ'
    rwa [core_arithmetic_eq_lem_17706 hL γ (hV core_arithmetic_eq_lem_15176)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := polynomial_rings_mem_lem_578 hL γ⁻¹ (h_subset_hyp_32 hτ')
    calc dim (artinGaloisDef_872 M) (matrixLinearDef_428 M (arithmeticAction γ⁻¹.1 τ')) = dim (artinGaloisDef_872 M) (matrixLinearDef_428 M τ') := by
          rw [← core_arithmetic_eq_of_abs_lem_38 hL polynomial_rings_eq_lem_148 hs h_eq_hyp_4524 γ hτ, core_arithmetic_eq_lem_540 hL γ (h_subset_hyp_32 hτ')]
      _ ≤ dim (artinGaloisDef_872 M) (matrixLinearDef_428 M (arithmeticAction γ.1 p)) + dim (artinGaloisDef_872 M) W' := h_step_hyp_46212 τ' hτ'
      _ = dim (artinGaloisDef_872 M) (matrixLinearDef_428 M p) + dim (artinGaloisDef_872 M) (arithmeticAction γ⁻¹.1 '' W') := by
          rw [core_arithmetic_eq_of_abs_lem_38 hL polynomial_rings_eq_lem_148 hs h_eq_hyp_4524 γ hp, h_step_hyp_2704]
