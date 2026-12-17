module

public import Proofs.Prime.PrimeLogFinset5
public import Proofs.Calculus.PrimeComplexDeriv3
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace aux_sym_10207

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def auxDef_13879 (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def complexDef_342 (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def AuxNs208.complexCardSumDef (D : AuxNs208 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    complexDef_342 ξ h s

end aux_sym_10207
