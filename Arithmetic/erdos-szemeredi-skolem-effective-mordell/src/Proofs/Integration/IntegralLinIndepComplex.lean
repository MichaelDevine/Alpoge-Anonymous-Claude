module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Real Finset

def linIndepComplexNormDef (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ (ω₁ ω₂ c : ℂ) (R : ℝ), LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ ξ ∈ S, ‖ξ.1 * ω₁ + ξ.2 * ω₂ - c‖ = R

def aux_sym_1195 (l : ℕ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin l => S, ∑ y ∈ Fintype.piFinset fun _ : Fin l => S with ∑ i, x i = ∑ i, y i,
    (∏ i, b (x i)) * ∏ i, b (y i)

def complexExpFinsetDef_3 (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ ξ ∈ S, a ξ * Complex.exp (2 * π * Complex.I * (ξ.1 * x + ξ.2 * y))

def auxDef_249 (p : ℝ) (f : ℝ → ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖f x y‖ ^ p

def finsetSumDef_121 (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (S : Finset (ℤ × ℤ)), linIndepComplexNormDef S → ∀ b : ℤ × ℤ → ℝ,
  (∀ ξ, 0 ≤ b ξ) → aux_sym_1195 l S b ≤ K l * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def complexNormFinsetDef_5 (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ S : Finset (ℤ × ℤ), linIndepComplexNormDef S →
  ∀ a : ℤ × ℤ → ℂ, auxDef_249 p (complexExpFinsetDef_3 S a) ≤ K l * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2)

open Laplacian in
def linIndepComplexDef_3 (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ ω₁ ω₂ : ℂ,
  LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
    (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
      auxDef_249 p (fun x y => F (x * ω₁ + y * ω₂)) ≤ K l * auxDef_249 2 (fun x y => F (x * ω₁ + y * ω₂)) ^ (p / 2)

end AuxNs3019.AuxNs4405
