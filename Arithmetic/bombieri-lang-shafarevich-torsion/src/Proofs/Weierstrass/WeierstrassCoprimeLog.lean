module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

def weierstrassDef_66 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def weierstrassCoprimeDef : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (weierstrassDef_66 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ aux_sym_5228 W ≤ 4 * aux_sym_9553 (a * b * c)

def weierstrassCoprimeLogDef : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ IsGloballyMinimalInternal W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (weierstrassDef_66 a b).baseChange ℚ) ∧
      aux_sym_5228 W ≤ 4 * aux_sym_9553 (a * b * c) ∧
      log c ≤ (2 + η) * faltingsHeightIntInternal W + C

def auxDef_8195 : Prop := weierstrassCoprimeDef → weierstrassComplexDef → weierstrassComplexNormDef_4 → weierstrassCoprimeLogDef

def auxDef_4606 : Prop := weierstrassCoprimeLogDef → weierstrassLogDef_7 → aux_decl_844

end AuxNs3019
