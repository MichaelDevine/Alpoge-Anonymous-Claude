module
public import Proofs.General.AuxDefs20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs324
open Dual IntermediateField Filter
open scoped NNReal

def valuationAlgHomNnrealDef_15 : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Ω] (s : aux_sym_3292)
  (η : Valuation F ℝ≥0) (w₀ : Valuation Ω ℝ≥0) (a a' : F →ₐ[aux_sym_7787] Ω) (g : ℕ) (t : Fin g → F), AuxNs146 aux_sym_7787 t →
  AuxNs4021 s.v η t → aux_sym_6637 w₀ a = η → (∀ i, w₀ (a (t i) - a' (t i)) < 1) → ∀ f, ¬valuationRingHomAlgHomDef_2 a w₀ ![a' f]

def valuationAlgHomEventuallyDef : Prop := ∀ (Φ Ψ : Type) [Field Φ] [Field Ψ] [Algebra aux_sym_7787 Φ] [Algebra aux_sym_7787 Ψ]
  (W : Valuation Ψ ℝ≥0) (w : Valuation Φ ℝ≥0) (l l' : ℕ → Φ →ₐ[aux_sym_7787] Ψ) (S : Set Φ), (∀ n, aux_sym_6637 W (l n) = w) →
  (∀ n, aux_sym_6637 W (l' n) = w) → adjoin aux_sym_7787 S = ⊤ →
  (∀ y ∈ S, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε) →
    ∀ y, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, W (l' n y - l n y) ≤ ε

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs324
