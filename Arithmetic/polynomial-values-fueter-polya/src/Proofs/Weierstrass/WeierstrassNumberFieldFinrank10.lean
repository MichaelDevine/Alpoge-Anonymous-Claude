module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open NumberField Module IsDedekindDomain

def auxDef_13720 {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ) : Prop :=
  ∃ L₁ L₂ : PeriodPair, weierstrassComplexDef_10 (W₁.map σ) L₁ ∧ weierstrassComplexDef_10 (W₂.map σ) L₂ ∧
    ∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice

def weierstrassNumberFieldRingHomDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ),
    W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → auxDef_13720 W₁ W₂ σ α → IsAlgebraic ℚ α

def weierstrassNumberFieldRingHomDef_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (σ : F →+* ℂ) (α : ℂ)
    (τ : ℂ ≃+* ℂ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → auxDef_13720 W₁ W₂ σ α →
      auxDef_13720 W₁ W₂ ((τ : ℂ →+* ℂ).comp σ) (τ α)

def weierstrassZmodDef_2 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, weierstrassZmodDef_3 W p e ∧ ∀ σ, ∃ c : ZMod p, ∀ v, aux_sym_5431 W σ (e v) = e (c • v)

def weierstrassNumberFieldFinrankDef_39 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (v : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → (p : 𝓞 F) ∈ v.asIdeal →
      v.valuation F (aux_sym_4971 W) ≤ 1 → weierstrassZmodDef_2 W p →
      p ≤ 144 * finrank ℚ F + 1

def weierstrassNumberFieldFinrankDef_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 144 * 480 * finrank ℚ F + 1 < p → auxDef_14281 W₁ W₂ p → ¬ weierstrassRingHomComplexDef_2 W₁ W₂ →
      (weierstrassRingHomComplexDef_3 W₁ → weierstrassMatrixZmodDef_4 W₁ p) → weierstrassRingHomComplexDef_5 W₁ W₂

def auxDef_3562 : Prop :=
  weierstrassComplexDef_31 → weierstrassComplexDef_18 → weierstrassNumberFieldFinrankDef_39 → weierstrassNumberFieldFinrankDef_57

end AuxNs3019
