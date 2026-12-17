module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace GaloisImagesInternal

def aux_sym_4781 (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev AuxNs395 (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def aux_sym_47 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    AuxNs395 W →+ AuxNs395 W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def auxDef_3070 (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def aux_sym_6058 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ AuxNs395 W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, aux_sym_47 W σ (e v) = e (g.1 *ᵥ v)

def aux_sym_142 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ AuxNs395 W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, aux_sym_47 W σ (e v) = e (g.1 *ᵥ v)

def aux_sym_66 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ AuxNs395 W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, aux_sym_47 W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def weierstrassDef (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : AuxNs395 W, addOrderOf T = p ∧ ∀ σ, aux_sym_47 W σ T ∈ AddSubgroup.zmultiples T

def auxDef_122 (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], auxDef_3070 W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → aux_sym_6058 W p ∧ (¬(p : ℤ) ∣ discr F → aux_sym_142 W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (aux_sym_6058 W p ∨ weierstrassDef W p) ∧ ¬aux_sym_66 W p)

def aux_decl_146 : Prop := ∀ A E : ℕ, aux_sym_4781 A E → auxDef_122 ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end GaloisImagesInternal
