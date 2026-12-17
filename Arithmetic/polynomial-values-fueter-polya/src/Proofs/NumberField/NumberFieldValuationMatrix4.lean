module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

noncomputable def complexDef_102 (c : ℕ) : ℍ :=
  if c = 0 then UpperHalfPlane.mk (-1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I) (by simp)
  else UpperHalfPlane.I

def auxDef_13531 (c : ℕ) : Fin 3 := if c = 0 then 2 else 1

def numberFieldValuationRingHomDef {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ x : L, x ≠ 0 → v' ⟨ι x, hK x⟩ = (2 : ℝ≥0) ^ (-aux_sym_7900 w x)

def subfieldZmodComplexDef (K : Subfield ℂ) (p c : ℕ) : Prop :=
  ∀ (γ : SL(2, ℤ)) (k : Fin 3) (a b : Fin 2 → ZMod p),
    zmodComplexDef_17 k p a (γ • complexDef_102 c) ∈ K ∧ zmodComplexDef_13 p a b (γ • complexDef_102 c) ∈ K

def numberFieldValuationRingHomDef_4 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (k : Fin 3) (τ τ₀ : ℍ) (g : SL(2, ℤ)) (K : Subfield ℂ) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : zmodComplexDef_17 k p a τ ∈ K) (h₂ : zmodComplexDef_17 k p a (g • τ₀) ∈ K),
    v' ⟨_, h₂⟩ ≤ 1 ∧ v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1

end AuxNs3019
