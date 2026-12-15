import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open NumberField Height MvPolynomial Module WittSubspaceNs424

namespace AbelianHeightsNs578

theorem matrix_det_eq_lem_132 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : abelianHeightsDef_496 (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [abelianHeightsDef_496]

theorem abelian_heights_eq_zero_lem_206 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    IsMvpolyPolyFinPlaceExistsPred2 β (∅ : Set ι) x = 0 := by
  simp [IsMvpolyPolyFinPlaceExistsPred2]

end AbelianHeightsNs578

open AbelianHeightsNs578 in
theorem abelian_heights_eq_lem_114 : AbelianHeightsNs578 := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard h_step_hyp_47216 F _ _ x v _ _ witt_subspace_eq_zero_lem_174 diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_sum_hyp_218
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard h_step_hyp_47216 F x v witt_subspace_eq_zero_lem_174 diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_sum_hyp_218 with hH | hle
  · exact Or.inl hH
  · right
    simp only [matrix_det_eq_lem_132, abelian_heights_eq_zero_lem_206]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end Arithmetic2.AbelianHeightsStateNs
