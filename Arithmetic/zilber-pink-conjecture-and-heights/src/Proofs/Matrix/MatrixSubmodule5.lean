import Proofs.IntermediateField.IntermediateFieldMvpolyPoly41

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Top
open Matrix Lie

def matrixSubmoduleDef_14 : Prop := ∀ m (L' : MatrixSumStruct m), ∀ J' ∈ aux_sym_8060 L', ∀ E' r A (P' : AuxNs2409 L' J' E' (r := r) A ⊤) E, aux_sym_3590 E' → aux_sym_3590 E → E' ≤ E →
  ∃ (n : ℕ) (L : MatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ), AuxNs79 L L' φ ∧ aux_sym_833 φ *ᵥ J' ∈ aux_sym_8060 L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : aux_sym_5046 n ℚ) (x : aux_sym_3583 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : AuxNs2409 L (aux_sym_833 φ *ᵥ J') E A ⊤, P.aux_sym_142 ∧ P.μ = P'.μ
theorem aux_lem_14575 (h : matrixSubmoduleDef_14) : auxDef_10730 := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end aux_sym_6671.Top
