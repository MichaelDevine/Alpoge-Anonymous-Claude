module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNs2320

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
open MvPolynomial Arithmetic2.V.EffectiveForm

def PolynomialRingsNs340 : Prop := ∀ (κ ι : Type) [DecidableEq ι] (φ : κ → ι) (a : ι), Function.Injective φ →
  (∀ k, φ k ≠ a) → ∀ (g : ℕ) (P : MvPolynomial κ ℤ), Bounded2 g P → ∃ Q : MvPolynomial ι ℤ,
    (∃ k, Q.IsHomogeneous k) ∧ Q.totalDegree ≤ g ∧ (∀ m, (Q.coeff m).natAbs ≤ 2 ^ g) ∧
    (∀ j ∈ Q.vars, j = a ∨ j ∈ Set.range φ) ∧
    ∀ (A : Type) [CommRing A] (z : ι → A), z a = 1 → aeval z Q = aeval (z ∘ φ) P ∧
      ∀ k, aeval z (pderiv (φ k) Q) = aeval (z ∘ φ) (pderiv k P)

def PolynomialRingsNs1364 : Prop := ∀ (κ : Type) [Fintype κ] (n k : ℕ) (H : MvPolynomial (Option κ) ℤ), H ≠ 0 →
  H.IsHomogeneous k → H.totalDegree ≤ n → (∀ m, (H.coeff m).natAbs ≤ n) → ∃ H' : MvPolynomial κ ℤ, H' ≠ 0 ∧
    Bounded2 ((n + 1) ^ (Fintype.card κ + 2)) H' ∧
      ∀ (A : Type) [CommRing A] (z : κ → A), aeval (fun o => o.elim 1 z) H = aeval z H'

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1836
