import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open NumberField Height MvPolynomial Module

def IsPolynomialRingsLePred30 (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def CombinatoricsGraphNs564 : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ IsPolynomialRingsLePred30 q D ↔ μ.degree = D) ∧ (0 < q → (IsPolynomialRingsLePred30 q D).card ≤ (D + 1) ^ (q - 1))

def MatrixLinearNs146 : Prop :=
  IsMvpolyPolyIdealEqZeroPred → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (IsFinrankNeZeroPred q m) →
      g ∈ Submodule.span F (Set.range fun p : IsPolynomialRingsLePred30 q (IsFinrankNeZeroPred q m - m) × ι => monomial p.1.1 1 * f p.2)

def MatrixLinearNs1152 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ IsCoreArithmeticExistsPred526 : IsPolynomialRingsLePred30 q D → β, (Matrix.of fun μ ν : IsPolynomialRingsLePred30 q D => (e (IsCoreArithmeticExistsPred526 μ)).coeff ν).det ≠ 0

def PolynomialRingsNs2234 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (IsCoreArithmeticExistsPred526 : IsPolynomialRingsLePred30 q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : IsPolynomialRingsLePred30 q D => (e (IsCoreArithmeticExistsPred526 μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : IsPolynomialRingsLePred30 q D => g.coeff ν)
          (Matrix.of fun μ ν : IsPolynomialRingsLePred30 q D => (e (IsCoreArithmeticExistsPred526 μ)).coeff ν).adjugate μ) * e (IsCoreArithmeticExistsPred526 μ)

def LogHeightFinrankMatrixStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def AbelianHeightsNs326 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : IsPolynomialRingsLePred30 q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def AbelianHeightsNs498 : Prop :=
  IsMvpolyPolyIdealEqZeroPred → CombinatoricsGraphNs564 → MatrixLinearNs146 → MatrixLinearNs1152 → PolynomialRingsNs2234 → LogHeightFinrankMatrixStruct2 → AbelianHeightsNs326 →
    IsMvpolyPolyLogHeightEqZeroPred2

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
