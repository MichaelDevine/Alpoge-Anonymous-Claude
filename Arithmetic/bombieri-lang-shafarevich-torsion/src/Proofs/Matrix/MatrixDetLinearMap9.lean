module
public import Proofs.MvPolynomial.MvpolyMatrixDet65

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry

namespace AuxNs6036

variable {F : Type} [Field F]

private def matrixLinearMapComplexDef_17 (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem complex_deriv_subset_of_matrix_lem (hD : matrixDetRingHomDef_13) (A : AuxNs6036 F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : complex_deriv_aux t u) (hN : N.det ≠ 0) (f : A.auxDef_212)
    (V₀ : Set (Fin A.dim → ℂ)) (h_step_47763 : IsOpen V₀) (aux_sym_8036 : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.AuxNs5367 (A.aux_sym_7692 u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := matrixLinearMapComplexDef_17 A.dim N M
  refine ⟨fun z ↦ aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    h_step_47763.inter ((hu.aux_sym_4241 W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, h_step_52143⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ h_step_47763 aux_sym_8036
    exact ⟨z, hz, h_step_52143⟩
  · exact ((hu.aux_sym_4241 W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end AuxNs6036

theorem aux_lem_15353 : auxDef_13548 := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ h_step_47763 aux_sym_8036
  exact A.complex_deriv_subset_of_matrix_lem hD σ t u N M hM hu hN f V₀ h_step_47763 aux_sym_8036

end aux_sym_5167.aux_sym_6953
