module
public import Proofs.General.AuxModule81
public import Mathlib.NumberTheory.Padics.PadicNorm

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs100
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def logSumDef_15 (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν) : ℝ :=
  Real.log |((matrixDetDef_2 x v I : ℚ) : ℝ)| +
    ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDetDef_2 x v (b q)) : ℚ) : ℝ) -
      if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then Real.log (q : ℕ) else 0)

def auxDef_2337 : Prop := ∀ (Z σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (z : Z → ℚ)
  (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (E : ℝ), numberFieldDef_32 z x v E ↔
    ∀ (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν), matrixDetDef_2 x v I ≠ 0 → (∀ q, matrixDetDef_2 x v (b q) ≠ 0) →
      logSumDef_15 z x v I b ≤ E

end aux_sym_5167.AuxNs6785.AuxNs100
