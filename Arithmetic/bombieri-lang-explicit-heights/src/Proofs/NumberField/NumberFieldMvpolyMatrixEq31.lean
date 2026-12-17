import Proofs.NumberField.NumberFieldMvpolyPoly8

noncomputable section
namespace aux_sym_5167.AuxNs409
open NumberField Height MvPolynomial Module AuxNs2565

namespace AuxNs6847

theorem matrix_det_eq_lem_54 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : matrixDef_211 (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [matrixDef_211]

theorem eq_zero_of_number_field_lem_19 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    numberFieldIdealLogDef_6 β (∅ : Set ι) x = 0 := by
  simp [numberFieldIdealLogDef_6]

end AuxNs6847

open AuxNs6847 in
theorem aux_lem_1384 : AuxNs6847 := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard h_step_41736 F _ _ x v _ _ aux_sym_6647 aux_sym_6395 aux_sym_6589 h_step_35907
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard h_step_41736 F x v aux_sym_6647 aux_sym_6395 aux_sym_6589 h_step_35907 with hH | hle
  · exact Or.inl hH
  · right
    simp only [matrix_det_eq_lem_54, eq_zero_of_number_field_lem_19]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end aux_sym_5167.AuxNs409
