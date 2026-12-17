module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs5058
open Polynomial
open scoped NNReal

def ringHomDef_83 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L)
  (b : K →+* E) (c : L →+* F) (ψ : E →+* F), IsCompositumInternal a b c ψ → IsCompositumInternal b a ψ c

def AuxNs2387 : Prop := ∀ (K F₁ F₂ F : Type) [Field K] [Field F₁] [Field F₂] [Field F] [Algebra K F₁]
  [Algebra K F₂] [Algebra K F] (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂),
  IsCompositumInternal (algebraMap K F₂) (algebraMap K F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F) →
  ∀ (n : ℕ) (x : Fin n → F), (∀ j, x j ∈ IntermediateField.adjoin K (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂))) →
    (∀ c : Fin n → K₀, ∑ j, i₂ (c j) * x j = 0 → c = 0) → ∀ f : Fin n → F₂, ∑ j, i₂ (f j) * x j = 0 → f = 0

def AuxNs4485 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] [Algebra K L] [Algebra K E]
  [Algebra E F] (c : L →+* F) (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (y : L),
  IsCompositumInternal (algebraMap K L) (algebraMap K E) c (algebraMap E F) → (∀ x, v (c x) = u x) → AuxNs6535 K u y →
    AuxNs6535 E v (c y)

end AuxNs5058
end aux_sym_5167.aux_sym_6953.Dual
