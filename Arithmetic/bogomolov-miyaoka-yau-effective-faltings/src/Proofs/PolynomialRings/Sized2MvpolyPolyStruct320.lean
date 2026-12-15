module
public import Proofs.WittSubspace.Sized2MvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height MvPolynomial

def MvpolyPolyStruct320 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q

def PolynomialRingsNs1594 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q

def MvpolyPolyStruct202 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), IsMvpolyPolySuppLePred22 (homogeneousComponent n P) ≤ IsMvpolyPolySuppLePred22 P

def MvpolyPolyTotDegStruct : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, IsMvpolyPolySuppLePred22 (f v) ≤ L) → IsMvpolyPolySuppLePred22 (bind₁ f G) ≤ IsMvpolyPolySuppLePred22 G * L ^ G.totalDegree

def PolynomialRingsNs1482 : Prop := MvpolyPolyStruct320 → PolynomialRingsNs1594 → MvpolyPolyTotDegStruct

def ConvexMeasureNs1882 : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, Arithmetic2.V.EffectiveForm.Bounded2 (g i) (f i)) →
      Arithmetic2.V.EffectiveForm.Bounded2 (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def PolynomialRingsNs1716 : Prop := PolynomialRingsNs1594 → ConvexMeasureNs1882

def MvpolyPolyTotDegStruct4 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ IsMvpolyPolySuppLePred22 P * R ^ P.totalDegree

def IsMvpolyPolyCoeffLePred20 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def IsMvpolyPolyCoeffLePred10 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (IsMvpolyPolySuppLePred22 P : ℝ) ≤ (M : ℝ) ^ n * V

def PolynomialRingsNs1250 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
