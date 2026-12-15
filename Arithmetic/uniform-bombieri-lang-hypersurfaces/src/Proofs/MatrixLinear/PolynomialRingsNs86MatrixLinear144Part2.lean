module
public import Proofs.PolynomialRings.EffectiveFormBounded2

@[expose] public section

noncomputable section
namespace MatrixLinearNs360.PolynomialRingsNs86
open MvPolynomial MatrixLinearNs360.EffectiveForm
open Fintype (card)

def matrixLinearDef_144 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def matrixLinearDef_702 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def MatrixLinearPolyNs : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def MatrixLinearNs2308 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def IsMvpolyPolyIdealEqZeroPred : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ matrixLinearDef_144 (card ι) g) ∧ ∑ i, h i * f i = 1

def IsMvpolyPolyExistsPred234 {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def MatrixLinearLinearNs2 : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), Bounded2 (matrixLinearDef_702 M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, Bounded2 (matrixLinearDef_702 M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (IsMvpolyPolyExistsPred234 Y c' ↔ IsMvpolyPolyExistsPred234 Y c)

def IsMatrixLinearEqPred600 : Prop := MatrixLinearPolyNs → MatrixLinearNs2308 → IsMvpolyPolyIdealEqZeroPred

def IsMatrixLinearEqPred666 : Prop := IsMvpolyPolyIdealEqZeroPred → MatrixLinearLinearNs2

end MatrixLinearNs360.PolynomialRingsNs86
