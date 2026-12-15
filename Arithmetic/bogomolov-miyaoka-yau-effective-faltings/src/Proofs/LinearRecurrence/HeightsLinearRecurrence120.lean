module
public import Proofs.WittSubspace.FrameLogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open Polynomial NumberField Height Module Arithmetic2.AbelianHeightsRootsNs.Frame

def linearRecurrenceDef_120 {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  logHeightNatDegDef (C (f.eval t)⁻¹ * reflect M (taylor t f))

def coeffNatDegDef_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((natDegDef_18 g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def IsMatrixDetSeparableExistsPred : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ IsAbsExistsPred356 N f → s₂ ∈ IsAbsExistsPred356 N f → s₃ ∈ IsAbsExistsPred356 N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          finPlaceCoeffSumDef (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            logHeightNatDegDef g = linearRecurrenceDef_120 (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (IsAbsExistsPred356 N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ IsAbsExistsPred356 N f, t ≠ s₁ →
                φ t ∈ IsAbsExistsPred356 N g ∧ wittSubspaceDef_406 g (φ t) = linearRecurrenceDef_120 (a * N) f t

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
