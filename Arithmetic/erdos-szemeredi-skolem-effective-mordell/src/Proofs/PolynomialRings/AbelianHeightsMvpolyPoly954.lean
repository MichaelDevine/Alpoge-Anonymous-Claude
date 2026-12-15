module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvpolyPolyDef_954 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, mvpolyPolyMvpolyDef_266 (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def sumDef_554 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def MvpolyPolyIdealStruct140 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) N = 0

def MvpolyPolyStruct300 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ mvpolyPolyDef_954 coord E N, x i₀ ≠ p i₀ → eval (sumDef_554 b p i₀ x) R = 0

def MvpolyPolyClosedStruct2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (sumDef_554 b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (mvpolyPolyIdealDef_82 a j) = eval p (mvpolyPolyIdealDef_82 a j)) →
      x = p

def MvpolyPolyStruct340 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ mvpolyPolyDef_954 coord E N,
      (∀ j, eval x (mvpolyPolyIdealDef_82 a j) = eval p (mvpolyPolyIdealDef_82 a j)) → x = p

def IsPolynomialRingsEqPred1626 : Prop :=
  MvpolyPolyClosedStruct2 → MvpolyPolyStruct300 →
    MvpolyPolyStruct340

def IsPolynomialRingsEqPred32 : Prop :=
  MvpolyPolyIdealStruct140 → MvpolyPolyStruct340 → MvpolyPolyIdealStruct46

end Arithmetic2.AbelianHeights
