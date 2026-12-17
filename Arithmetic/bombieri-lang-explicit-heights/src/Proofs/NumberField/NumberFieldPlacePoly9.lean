module
public import Proofs.NumberField.NumberFieldPlacePoly8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame
open Polynomial NumberField Height Module

def numberFieldPolyFinrankDef_35 : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, numberFieldPolyDef_25 f ≤ η →
    aux_decl_633 f 0 ≤ η → aux_decl_633 f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + aux_decl_633 f t)

def numberFieldPlacePolyDef_11 : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), polyEvalDef_35 f t y i ≠ 0) → (∀ i : Fin (a * N + 4), polyEvalDef_19 N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, AuxNs168 N f w → w (polyEvalDef_35 f t y (q w)) = 1) ∧
        AuxNs336 N (a * N) * aux_decl_633 f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (polyEvalDef_19 N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (polyEvalDef_19 N f t y (q w))) + C * finrank ℚ F

def numberFieldPolyFinrankDef_65 (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, numberFieldPolyDef_25 f ≤ η → aux_decl_633 f 0 ≤ η →
      aux_decl_633 f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ polyEvalDef_36 N f ∧ η ≤ aux_decl_633 f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < aux_decl_633 f t) → W.card ≤ k

def auxDef_2030 : Prop := numberFieldPolyFinrankDef_35 → numberFieldPlacePolyDef_11 → ∀ 𝒟 : Set ℕ, auxDef_190 𝒟 → numberFieldPolyFinrankDef_65 𝒟

end aux_sym_5167.AuxNs4620.Frame
