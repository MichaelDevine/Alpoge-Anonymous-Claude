module
public import Mathlib

@[expose] public section

noncomputable section
namespace MatrixLinearNs360.EffectiveForm
open MvPolynomial

def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def PolynomialRingsNs1488 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded2 g (q.coeff k)

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded2 e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded2 g a ∧ Bounded2 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def CombinatoricsGraphNs518 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → Bounded2 g P → Bounded2 g' P) ∧ Bounded2 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, Bounded2 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → Bounded2 g (C m : MvPolynomial σ ℤ)) ∧ (Bounded2 g P → Bounded2 g (-P)) ∧
  (Bounded2 g P → Bounded2 g Q → Bounded2 (g + 1) (P + Q)) ∧ (Bounded2 g P → Bounded2 g' Q → Bounded2 (g + g') (P * Q)) ∧
  (Bounded2 g P → ∀ k, Bounded2 (k * g) (P ^ k)) ∧ (Bounded2 g P → ∀ i, Bounded2 (2 * g) (pderiv i P)) ∧
  (Bounded2 g P → ∀ f : σ → τ, Bounded2 g (rename f P)) ∧ (Bounded2 g P → P.support.card ≤ 2 ^ g) ∧
  (Bounded2 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, Bounded2 g' (f i)) → Bounded2 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded2 g (f i)) →
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, Bounded2 g (M i j)) →
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, Bounded2 g R → ∀ a, Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, Bounded2 g R → PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) → Bounded2 (2 * g + 1) R

end MatrixLinearNs360.EffectiveForm
