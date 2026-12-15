module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart47
public import Mathlib.NumberTheory.Padics.PadicNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.Frames2
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def IsPadicNormLogPrimeExistsPred (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν) : ℝ :=
  Real.log |((matrixDetDef_4 x v I : ℚ) : ℝ)| +
    ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDetDef_4 x v (b q)) : ℚ) : ℝ) -
      if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then Real.log (q : ℕ) else 0)

def PrimeStruct18 : Prop := ∀ (Z σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (z : Z → ℚ)
  (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (E : ℝ), IsPrimeSpectrumPropPred6 z x v E ↔
    ∀ (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν), matrixDetDef_4 x v I ≠ 0 → (∀ q, matrixDetDef_4 x v (b q) ≠ 0) →
      IsPadicNormLogPrimeExistsPred z x v I b ≤ E

end Arithmetic2.TorusFourierNs28.Frames2
