module
public import Proofs.Measure.MeasureMvpolyPoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {ι : Type}

def mvpolyIdealComplexDef_26 (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def mvpolyPolyIdealDef_2 (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (fun j => eval x (coord j)) (x i) = 0

def mvpolyIdealComplexDef_24 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ mvpolyIdealComplexDef_26 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      mvpolyPolyIdealDef_2 P (mvpolyComplexSumDef a)

def mvpolyIdealComplexDef_46 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d), P.IsPrime → 𝒢.aux_decl_163 P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ mvpolyIdealComplexDef_26 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def mvpolyIdealComplexDef_62 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : AuxNs6719 ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.aux_decl_163 P h → mvpolyPolyIdealDef_2 P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def auxDef_1310 : Prop :=
  mvpolyIdealComplexDef_24 → mvpolyIdealComplexDef_46 → mvpolyIdealComplexDef_62 → mvpolyIdealComplexDef_61

end aux_sym_5167.aux_sym_6953
