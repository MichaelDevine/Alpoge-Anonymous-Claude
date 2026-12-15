module
public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct26

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry

namespace AbelianVariety

variable {F : Type} [Field F]

private def matrixDef_692 (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap (N.mulVecLin ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))

private theorem schemes_curves_exists_of_matrix_det_lem (hD : MatrixDetStruct26) (A : AbelianVariety F)
    (σ : F →+* ℂ) {U₀ : A.toOver.left.Opens} (t : Fin A.dim → Γ(A.toOver.left, U₀))
    (u : (Fin A.dim → ℂ) →+ A.points_2 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ)
    (hM : 0 < M) (hu : SchemesCurvesStruct122 t u) (hN : N.det ≠ 0) (f : A.SchemesCurvesStruct8)
    (V₀ : Set (Fin A.dim → ℂ)) (h_step_hyp_53970 : IsOpen V₀) (coeff_ne_zero_of_val_lem : V₀.Nonempty) :
    ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      DifferentiableOn ℂ h V ∧ A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f h V := by
  obtain ⟨W, hxW, s, hs⟩ := A.toOver.left.presheaf.exists_germ_eq f
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  set L := matrixDef_692 A.dim N M
  refine ⟨fun z ↦ sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W s,
    V₀ ∩ {z | ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M z)).left ⁻¹ᵁ W}, Set.inter_subset_left,
    h_step_hyp_53970.inter ((hu.coreArithmeticDef_1122 W s).1.preimage L.continuous), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, h_le_hyp_14420⟩ := hD F A σ U₀ t u N M hM hu hN W this V₀ h_step_hyp_53970 coeff_ne_zero_of_val_lem
    exact ⟨z, hz, h_le_hyp_14420⟩
  · exact ((hu.coreArithmeticDef_1122 W s).2.comp L.differentiableOn (fun z hz ↦ hz)).mono
      Set.inter_subset_right
  · exact ⟨W, inferInstance, s, hs, fun z hz ↦ ⟨hz.2, rfl⟩⟩

end AbelianVariety

theorem schemes_curves_eq_lem_1900 : IsSchemesCurvesEqPred372 := by
  intro hD F _ A σ U t u N M hM hu hN f V₀ h_step_hyp_53970 coeff_ne_zero_of_val_lem
  exact A.schemes_curves_exists_of_matrix_det_lem hD σ t u N M hM hu hN f V₀ h_step_hyp_53970 coeff_ne_zero_of_val_lem

end Arithmetic2.AbelianHeights
