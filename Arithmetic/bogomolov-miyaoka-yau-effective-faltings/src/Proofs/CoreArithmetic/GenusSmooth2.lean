import Proofs.MatrixLinear.GenusCoreArithmeticNs2430
import Proofs.CoreArithmetic.MilnorWoodTowerConstants

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus

variable {X : Type} {n g : ℕ}

def CoreArithmeticNs2430.Smooth2 {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def IsModel (C : ℂ → CoreArithmeticNs2430 ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → CoreArithmeticNs2430 ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).card_le_of_prime_lem_16 = (C' 0).card_le_of_prime_lem_16 ∧ (C' s).CoreArithmeticModelNs) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).MatrixLinearNs62 (C' s) (s ^ e) (Φ s)

def IsCoreArithmeticExistsPred28 [TopologicalSpace X] (U : MatrixLinearNs626 X n) (C : X → CoreArithmeticNs2430 ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ →
  (∃ N e C', IsModel (C ∘ σ) N e C' ∧ ¬ (C' 0).ArtinGaloisNs2700 ∧ IsLogNormAbsEventuallyPred σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → IsLogNormAbsEventuallyPred σ θ 0)) ∧
  (IsLogNormAbsEventuallyPred σ θ 0 → ∃ N C', IsModel (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def IsContExistsPred20 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : CoreArithmeticNs2430 R g),
  0 < g → C.CoreArithmeticModelNs → C.Smooth2 → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    IsCoreArithmeticExistsPred28 U (fun x => C.map (ρ x)) ψ θ → ∃ A : TowerConstants X, A.MatrixLinearStruct6 U ψ ∧ A.IsCoreArithmeticIffPred86 U θ

end Arithmetic2.MilnorWood.Genus
