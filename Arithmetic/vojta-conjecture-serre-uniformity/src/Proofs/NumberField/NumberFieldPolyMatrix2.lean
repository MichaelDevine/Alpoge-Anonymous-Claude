module
public import Proofs.NumberField.NumberFieldPlacePoly9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028
open Polynomial NumberField Height Module aux_sym_5167.AuxNs4620.Frame

def aux_decl_726 {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  numberFieldPolyDef_25 (C (f.eval t)⁻¹ * reflect M (taylor t f))

def polyCoeffISupDef {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((polyDef_146 g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def numberFieldPolyMatrixDef_5 : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ polyEvalDef_36 N f → s₂ ∈ polyEvalDef_36 N f → s₃ ∈ polyEvalDef_36 N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          polyMatrixFinsetDef (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            numberFieldPolyDef_25 g = aux_decl_726 (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (polyEvalDef_36 N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ polyEvalDef_36 N f, t ≠ s₁ →
                φ t ∈ polyEvalDef_36 N g ∧ aux_decl_633 g (φ t) = aux_decl_726 (a * N) f t

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
