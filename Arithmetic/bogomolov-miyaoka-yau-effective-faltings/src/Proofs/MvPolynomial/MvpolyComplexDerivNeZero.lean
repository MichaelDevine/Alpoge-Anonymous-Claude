import Proofs.Measure.MeasureMvpolyPoly

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

variable {N : ℕ}

inductive AuxNs423 (S : Set (AuxStruct22 N)) : ℝ → AuxStruct22 N → AuxStruct22 N → Prop
  | refl (p : AuxStruct22 N) (c : ℂ) : c ≠ 0 → AuxNs423 S 0 p (c • p)
  | step (L : ℝ) (p : AuxStruct22 N) (X : ℂ → AuxStruct22 N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → AuxNs423 S L p (X 0) →
        AuxNs423 S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def HyperbolicModuloInternal (S Δ : Set (AuxStruct22 N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, AuxNs423 S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def mvpolyComplexEventuallyDef_12 : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (AuxStruct22 M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  complexDef_118 S → HyperbolicModuloInternal S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.aux_sym_8060, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.aux_sym_8060, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.derivDef x D

def auxDef_2868 : Prop := sum_aux_7 → complexDef_582 → mvpolyComplexEventuallyDef_12

end aux_sym_5167.AuxNs5459
