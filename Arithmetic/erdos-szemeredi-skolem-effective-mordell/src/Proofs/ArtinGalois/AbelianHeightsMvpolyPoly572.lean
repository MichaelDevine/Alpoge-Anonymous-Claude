module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

def mvpolyPolyDef_572 {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure PolynomialRingsNs2026 (n : ℕ) where
  mvpolyPolyDef_320 : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  mvpolyPolyMvpolyDef_170 : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  wittSubspaceDef_508 : MvPolynomial (Fin (n + 1)) ℤ
  IsCoprimeAbsNeZeroPred6 : MvPolynomial (Fin (n + 1)) ℤ

namespace PolynomialRingsNs2026

variable {n : ℕ} (s : PolynomialRingsNs2026 n)

def IsArtinGaloisNePred16 (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def IsMvpolyPolyNePred (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def degDef_2 : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def mvpolyPolyDef_740 (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.mvpolyPolyMvpolyDef_170 x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.degDef_2 (s.mvpolyPolyDef_740 '' s.others)

def PolynomialRingsNs232 : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.IsArtinGaloisNePred16 v) ∧
    (∀ v ∈ s.remainder.vars, s.IsMvpolyPolyNePred v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.IsArtinGaloisNePred16 v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.mvpolyPolyMvpolyDef_170 x).vars, s.IsMvpolyPolyNePred v) ∧
    (∀ v ∈ s.discriminant.vars, s.IsArtinGaloisNePred16 v) ∧
    s.wittSubspaceDef_508 * s.degDef_2 +
      s.IsCoprimeAbsNeZeroPred6 * pderiv (Fin.last n) s.degDef_2 = s.discriminant

def WittSubspaceNs8 (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.PolynomialRingsNs232 ∧ mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.degDef_2 ∈ P ∧
    (∀ x ∈ s.others, mvpolyPolyDef_572 s.mvpolyPolyDef_320 (s.mvpolyPolyDef_740 x) ∈ P) ∧
    mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.leading ∉ P ∧ mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.denominator ∉ P ∧
    mvpolyPolyDef_572 s.mvpolyPolyDef_320 s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.IsMvpolyPolyNePred v) →
      f.degreeOf (Fin.last n) < s.degree → mvpolyPolyDef_572 s.mvpolyPolyDef_320 f ∈ P → f = 0

def ArtinGaloisNs2492 (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ core_arithmetic_eq_lem_11594 : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.PolynomialRingsNs232 ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.degDef_2 * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      mvpolyPolyDef_572 s.mvpolyPolyDef_320 Δ ^ N * mvpolyPolyDef_572 s.mvpolyPolyDef_320 e ^ N ∈ Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594)) ∧
    mvpolyPolyDef_572 s.mvpolyPolyDef_320 Δ ∉ Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594)

end PolynomialRingsNs2026

def IsMvpolyPolyIdealExistsPred96 : Prop :=
  MatrixLinearNs2574 →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : PolynomialRingsNs810, c.mvpolyPolyProdDef n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List PolynomialRingsNs810) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (PolynomialRingsNs810.mvpolyPolyProdDef n)) →
      ∃ cs : List PolynomialRingsNs810, cs.length = l.length ∧ (PolynomialRingsNs810.polynomialRingsDef_58 (cs.zip l)).mvpolyPolyProdDef n = f

def IdealPrimeStruct56 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def IsMvpolyPolyIdealExistsPred4 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def SumStruct82 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def PolyInjNatDegStruct : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def IsMvpolyPolyIdealExistsPred8 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : PolynomialRingsNs2026 n, s.WittSubspaceNs8 P

def IsArtinGaloisEqPred132 : Prop :=
  SumStruct82 → PolyInjNatDegStruct → IsMvpolyPolyIdealExistsPred8

def IsMvpolyPolyIdealExistsPred82 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : PolynomialRingsNs2026 n), s.WittSubspaceNs8 P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def IsArtinGaloisEqPred1642 : Prop :=
  MvpolyPolyTotDegStruct46 → MvpolyPolyDegStruct2 → IsMvpolyPolyIdealExistsPred82

def IsMvpolyPolyIdealExistsPred118 : Prop :=
  ∀ (n : ℕ) (ρ core_arithmetic_eq_lem_11594 : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ core_arithmetic_eq_lem_11594) → c = 0) →
    ∃ (s : PolynomialRingsNs2026 n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.ArtinGaloisNs2492 Δ ρ core_arithmetic_eq_lem_11594

def IsArtinGaloisEqPred1050 : Prop :=
  IdealPrimeStruct56 → IsMvpolyPolyIdealExistsPred4 → IsMvpolyPolyIdealExistsPred8 → IsMvpolyPolyIdealExistsPred82 →
    IsMvpolyPolyIdealExistsPred118

def IsIdealExistsPred58 : Prop :=
  ∀ (n : ℕ) (ρ core_arithmetic_eq_lem_11594 : List PolynomialRingsNs810),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ core_arithmetic_eq_lem_11594).map (PolynomialRingsNs810.mvpolyPolyProdDef n)) → c = 0) →
    ∃ s : PolynomialRingsNs964, s.check n ρ core_arithmetic_eq_lem_11594 = true ∧
      (s.polynomialRingsDef_624 n).mvpolyPolyProdDef n ∉ Ideal.ofList ((ρ ++ core_arithmetic_eq_lem_11594).map (PolynomialRingsNs810.mvpolyPolyProdDef n))

def IsArtinGaloisEqPred1554 : Prop :=
  MatrixLinearNs2574 → IsMvpolyPolyIdealExistsPred96 → IsMvpolyPolyIdealExistsPred118 → IsIdealExistsPred58

def IsArtinGaloisEqPred126 : Prop :=
  MatrixLinearNs2574 → IsMvpolyPolyIdealExistsPred96 → IsIdealExistsPred58 → IsPolynomialRingsExistsPred168

end Arithmetic2.AbelianHeights
