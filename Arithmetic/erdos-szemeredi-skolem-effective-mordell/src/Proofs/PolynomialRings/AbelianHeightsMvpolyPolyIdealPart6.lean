module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type}

def IsMvpolyPolyIdealEqZeroPred8 (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def IsMvpolyPolyPropPred18 (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (fun j => eval x (coord j)) (x i) = 0

def MvpolyPolyIdealStruct50 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ IsMvpolyPolyIdealEqZeroPred8 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      IsMvpolyPolyPropPred18 P (mvpolyPolyIdealDef_82 a)

def MvpolyPolyIdealStruct108 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ IsMvpolyPolyIdealEqZeroPred8 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def MvpolyPolyIdealStruct200 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.IsPresentation P h → IsMvpolyPolyPropPred18 P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def IsPolynomialRingsEqPred88 : Prop :=
  MvpolyPolyIdealStruct50 → MvpolyPolyIdealStruct108 → MvpolyPolyIdealStruct200 → MvpolyPolyIdealStruct192

end Arithmetic2.AbelianHeights
