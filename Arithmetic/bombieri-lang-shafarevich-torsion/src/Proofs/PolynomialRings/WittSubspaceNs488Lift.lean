module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs488
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
def IsMvpolyPolyMvpolyExistsPred (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x y : Projectivization F (Fin (M + 1) → F)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ lift f x.rep = c • y.rep
def CoreArithmeticNs18 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (q β : ℕ)
    (P : Set (Projectivization F (Fin (M + 1) → F))) : Prop :=
  ∃ A : Fin (M + 1) → Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ j l, (A j l).IsHomogeneous (β - q)) ∧
    ∀ x ∈ P, ∀ j, x.rep j ^ β = ∑ l, eval x.rep (A j l * f l)
def IsAbelianHeightsExistsPred148 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Projectivization F (Fin (M + 1) → F)) :
    Prop := ∃ (i j : ℕ) (c : F), i < j ∧ (lift f)^[j] x.rep = c • (lift f)^[i] x.rep

def IsMvpolyPolyFinrankExistsPred94 (d : ℕ) : Prop := ∀ M q β : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ P : Set (Projectivization F (Fin (M + 1) → F)), P.Finite → (∀ x ∈ P, ∃ y ∈ P, IsMvpolyPolyMvpolyExistsPred f x y) →
        CoreArithmeticNs18 f q β P → P.ncard ≤ B

def IsPolynomialRingsEqPred422 : Prop := ∀ d, IsMvpolyPolyFinrankExistsPred94 d

def IsMvpolyPolyFinrankExistsPred78 : Prop := ∀ N q d : ℕ, 2 ≤ q → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
        {x | IsAbelianHeightsExistsPred148 f x}.encard ≤ B

def IsMvpolyPolyFinrankExistsPred26 : Prop := ∀ M q β d : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ (G : Type) [AddCommGroup G] (ι : G → Projectivization F (Fin (M + 1) → F)) (n : ℤ), Function.Injective ι →
        (∀ g, IsMvpolyPolyMvpolyExistsPred f (ι g) (ι (n • g))) → CoreArithmeticNs18 f q β (Set.range ι) → {g : G | IsOfFinAddOrder g}.encard ≤ B

def IsMvpolyPolyExistsPred250 : Prop := ∀ N q : ℕ, 1 ≤ q → ∃ β, q ≤ β ∧ ∀ (F : Type) [Field F] [CharZero F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F), (∀ l, (f l).IsHomogeneous q) →
    (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) → CoreArithmeticNs18 f q β Set.univ
def IsPolynomialRingsEqPred666 : Prop := IsMvpolyPolyFinrankExistsPred94 1 → IsPolynomialRingsEqPred422
def IsPolynomialRingsEqPred50 : Prop := IsMvpolyPolyExistsPred250 → IsPolynomialRingsEqPred422 → IsMvpolyPolyFinrankExistsPred78
def IsPolynomialRingsEqPred618 : Prop := IsPolynomialRingsEqPred422 → IsMvpolyPolyFinrankExistsPred26

end Arithmetic2.WittSubspaceNs488
