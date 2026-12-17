module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs6179

def intermediateFieldAlgHomComplexDef_2 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (A A' : IntermediateField aux_sym_7787 ℂ) (φ : A ≃ₐ[aux_sym_7787] A') (ι κ : Type)
  (v : ι → ℂ) (w : κ → ℂ), IsTranscendenceBasis A v → IsTranscendenceBasis A' w → ∀ e : ι ≃ κ,
    ∃ σ : ℂ ≃ₐ[aux_sym_7787] ℂ, (∀ x : A, σ x = φ x) ∧ ∀ l, σ (v l) = w (e l)

end AuxNs6179
end aux_sym_5167.aux_sym_6953.Dual
