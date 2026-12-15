module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrum6

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField Real Module AbcStatement

def IsDiscrFinrankAbsExistsPred12 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (primeSpectrumFinrankSumDef_4 a b c x + log |(discr F : ℝ)| / d) + C

def IsDiscrFinrankAbsExistsPred10 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * primeSpectrumFinrankSumDef_4 a b c x + A * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankAbsExistsPred2 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (primeSpectrumIdealNormIdealDef_4 W + log |(discr F : ℝ)| / d) + C

def IsDiscrFinrankAbsExistsPred32 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * primeSpectrumIdealNormIdealDef_4 W + A * (1 + log |(discr F : ℝ)|)

def IsDiscrFinrankSuppExistsPred4 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => IsAbsPrimeSpectrumExistsPred v W).Finite ∧
        primeSpectrumFinrankSumDef W ≤ (6 + ε) * (primeSpectrumFinrankSumDef_2 W + log |(discr F : ℝ)| / d) + C

def IsDiscrFinrankSuppExistsPred2 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => IsAbsPrimeSpectrumExistsPred v W).Finite ∧
        primeSpectrumFinrankSumDef W ≤ (6 + ε) * primeSpectrumFinrankSumDef_2 W + A * (1 + log |(discr F : ℝ)|)

end Arithmetic2.AbelianHeightsNs152
