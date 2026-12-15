module
public import Proofs.WittSubspace.EffectiveFormTangent2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs86
open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

def matrixLinearDef_144 (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def matrixLinearDef_702 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def matrixLinearDef_126 (M g : ℕ) : ℕ := matrixLinearDef_702 (M + 1) (matrixLinearDef_702 M g)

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

def IsSumExistsPred72 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [NumberField F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
  IsMvpolyPolyExistsPred234 Y (algebraMap F (AlgebraicClosure F) ∘ c) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (y : ι → E), Module.finrank F E ≤ matrixLinearDef_702 M g ^ M ∧ (∀ l, ht (y l) ≤ matrixLinearDef_702 M g ^ 3 * (1 + ∑ j, ht (c j))) ∧
      ∀ i, aeval (Sum.elim (algebraMap F E ∘ c) y) (Y i) = 0

def HeightTransfer : Prop := ∀ (σ γ ι κ κ' : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Fintype κ'] (M g : ℕ)
  (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card γ ≤ M → card ι ≤ M →
  (∀ i, Bounded2 g (V i)) → (∀ i, Bounded2 g (Y i)) →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), AlgebraicIndependent ℚ t →
    (∀ i, aeval (Sum.elim t c) (V i) = 0) → IsMvpolyPolyExistsPred234 Y c) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : σ → Ω) (c : γ → Ω), (∀ i, aeval (Sum.elim t c) (V i) = 0) →
    Exceptional (matrixLinearDef_126 M g) t ∨ IsMvpolyPolyExistsPred234 Y c

def IsMatrixLinearEqPred600 : Prop := MatrixLinearPolyNs → MatrixLinearNs2308 → IsMvpolyPolyIdealEqZeroPred
def IsMatrixLinearEqPred666 : Prop := IsMvpolyPolyIdealEqZeroPred → MatrixLinearLinearNs2
def IsMatrixLinearEqPred638 : Prop := MatrixLinearLinearNs2 → IsSumExistsPred72
def IsCoreArithmeticEqPred906 : Prop := MatrixLinearLinearNs2 → HeightTransfer

end Arithmetic2.PolynomialRingsNs86
