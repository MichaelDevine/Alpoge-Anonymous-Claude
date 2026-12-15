module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

noncomputable def abelianHeightsDef_154 (c : ℕ) : ℍ :=
  if c = 0 then UpperHalfPlane.mk (-1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I) (by simp)
  else UpperHalfPlane.I

def IsPrimeSpectrumEqZeroPred (c : ℕ) : Fin 3 := if c = 0 then 2 else 1

def IsPrimeSpectrumPropPred2 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ x : L, x ≠ 0 → v' ⟨ι x, hK x⟩ = (2 : ℝ≥0) ^ (-valPrimeSpectrumDef_6 w x)

def IsPrimeSpectrumZmodMemPred (K : Subfield ℂ) (p c : ℕ) : Prop :=
  ∀ (γ : SL(2, ℤ)) (k : Fin 3) (a b : Fin 2 → ZMod p),
    absZmodDef_24 k p a (γ • abelianHeightsDef_154 c) ∈ K ∧ zmodDef_236 p a b (γ • abelianHeightsDef_154 c) ∈ K

def IsPrimeSpectrumPropPred26 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (k : Fin 3) (τ τ₀ : ℍ) (g : SL(2, ℤ)) (K : Subfield ℂ) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : absZmodDef_24 k p a τ ∈ K) (h₂ : absZmodDef_24 k p a (g • τ₀) ∈ K),
    v' ⟨_, h₂⟩ ≤ 1 ∧ v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1

end Corollaries
