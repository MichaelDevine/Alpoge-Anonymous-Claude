module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField Real Module aux_sym_4157

def numberFieldFinrankLogDef_37 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (finrankSumDef_2 a b c x + log |(discr F : ℝ)| / d) + C

def numberFieldFinrankLogDef_20 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * finrankSumDef_2 a b c x + A * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_9 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (auxDef_3628 W + log |(discr F : ℝ)| / d) + C

def weierstrassNumberFieldFinrankDef_62 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * auxDef_3628 W + A * (1 + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_74 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => weierstrassDef_31 v W).Finite ∧
        weierstrassFinrankSumDef W ≤ (6 + ε) * (weierstrassFinrankSumDef_2 W + log |(discr F : ℝ)| / d) + C

def weierstrassNumberFieldFinrankDef_54 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => weierstrassDef_31 v W).Finite ∧
        weierstrassFinrankSumDef W ≤ (6 + ε) * weierstrassFinrankSumDef_2 W + A * (1 + log |(discr F : ℝ)|)

end aux_sym_5167.AuxNs1866
