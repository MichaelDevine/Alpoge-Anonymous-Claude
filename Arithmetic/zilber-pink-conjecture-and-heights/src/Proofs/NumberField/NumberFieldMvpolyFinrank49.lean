module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
def mvpolyDef_2 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x y : Projectivization F (Fin (M + 1) → F)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ lift f x.rep = c • y.rep
def AuxNs48 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (q β : ℕ)
    (P : Set (Projectivization F (Fin (M + 1) → F))) : Prop :=
  ∃ A : Fin (M + 1) → Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ j l, (A j l).IsHomogeneous (β - q)) ∧
    ∀ x ∈ P, ∀ j, x.rep j ^ β = ∑ l, eval x.rep (A j l * f l)
def auxDef_7416 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Projectivization F (Fin (M + 1) → F)) :
    Prop := ∃ (i j : ℕ) (c : F), i < j ∧ (lift f)^[j] x.rep = c • (lift f)^[i] x.rep

def numberFieldMvpolyFinrankDef_97 (d : ℕ) : Prop := ∀ M q β : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ P : Set (Projectivization F (Fin (M + 1) → F)), P.Finite → (∀ x ∈ P, ∃ y ∈ P, mvpolyDef_2 f x y) →
        AuxNs48 f q β P → P.ncard ≤ B

def auxDef_4068 : Prop := ∀ d, numberFieldMvpolyFinrankDef_97 d

def numberFieldMvpolyFinrankDef_70 : Prop := ∀ N q d : ℕ, 2 ≤ q → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
        {x | auxDef_7416 f x}.encard ≤ B

def numberFieldFinrankDef_22 : Prop := ∀ M q β d : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ (G : Type) [AddCommGroup G] (ι : G → Projectivization F (Fin (M + 1) → F)) (n : ℤ), Function.Injective ι →
        (∀ g, mvpolyDef_2 f (ι g) (ι (n • g))) → AuxNs48 f q β (Set.range ι) → {g : G | IsOfFinAddOrder g}.encard ≤ B

def mvpolyAevalDef_85 : Prop := ∀ N q : ℕ, 1 ≤ q → ∃ β, q ≤ β ∧ ∀ (F : Type) [Field F] [CharZero F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F), (∀ l, (f l).IsHomogeneous q) →
    (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) → AuxNs48 f q β Set.univ
def auxDef_6116 : Prop := numberFieldMvpolyFinrankDef_97 1 → auxDef_4068
def auxDef_878 : Prop := mvpolyAevalDef_85 → auxDef_4068 → numberFieldMvpolyFinrankDef_70
def auxDef_5555 : Prop := auxDef_4068 → numberFieldFinrankDef_22

end aux_sym_5167.AuxNs3002
