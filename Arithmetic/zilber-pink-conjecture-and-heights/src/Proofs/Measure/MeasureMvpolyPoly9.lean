module
public import Proofs.Measure.MeasureMvpolyPoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def mvpolyPolyComplexDef_29 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, auxDef_8561 (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def complexSumDef_60 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def mvpolyIdealComplexDef_55 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.aux_sym_313 x) N = 0

def mvpolyPolyComplexDef_34 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ mvpolyPolyComplexDef_29 coord E N, x i₀ ≠ p i₀ → eval (complexSumDef_60 b p i₀ x) R = 0

def mvpolyComplexEvalDef_38 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (complexSumDef_60 b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (mvpolyComplexSumDef a j) = eval p (mvpolyComplexSumDef a j)) →
      x = p

def mvpolyPolyComplexDef_40 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ mvpolyPolyComplexDef_29 coord E N,
      (∀ j, eval x (mvpolyComplexSumDef a j) = eval p (mvpolyComplexSumDef a j)) → x = p

def auxDef_13599 : Prop :=
  mvpolyComplexEvalDef_38 → mvpolyPolyComplexDef_34 →
    mvpolyPolyComplexDef_40

def auxDef_531 : Prop :=
  mvpolyIdealComplexDef_55 → mvpolyPolyComplexDef_40 → mvpolyIdealComplexDef_23

end aux_sym_5167.aux_sym_6953
