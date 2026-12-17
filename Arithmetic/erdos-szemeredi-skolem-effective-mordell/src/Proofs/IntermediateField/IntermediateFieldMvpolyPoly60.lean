module
public import Proofs.MvPolynomial.MvpolyIdealPrime
public import Proofs.MvPolynomial.MvpolyFinsetAeval

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

def mvpolyAlgHomAevalDef_12 {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure AuxNs6050 (n : ℕ) where
  aux_sym_2463 : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  aux_sym_4433 : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  aux_sym_5131 : MvPolynomial (Fin (n + 1)) ℤ
  aux_sym_6079 : MvPolynomial (Fin (n + 1)) ℤ

namespace AuxNs6050

variable {n : ℕ} (s : AuxNs6050 n)

def auxDef_9500 (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def auxDef_509 (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def auxDef_5703 : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def mvpolyDef_168 (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.aux_sym_4433 x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.auxDef_5703 (s.mvpolyDef_168 '' s.others)

def AuxNs781 : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.auxDef_9500 v) ∧
    (∀ v ∈ s.remainder.vars, s.auxDef_509 v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.auxDef_9500 v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.aux_sym_4433 x).vars, s.auxDef_509 v) ∧
    (∀ v ∈ s.discriminant.vars, s.auxDef_9500 v) ∧
    s.aux_sym_5131 * s.auxDef_5703 +
      s.aux_sym_6079 * pderiv (Fin.last n) s.auxDef_5703 = s.discriminant

def AuxNs38 (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.AuxNs781 ∧ mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.auxDef_5703 ∈ P ∧
    (∀ x ∈ s.others, mvpolyAlgHomAevalDef_12 s.aux_sym_2463 (s.mvpolyDef_168 x) ∈ P) ∧
    mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.leading ∉ P ∧ mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.denominator ∉ P ∧
    mvpolyAlgHomAevalDef_12 s.aux_sym_2463 s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.auxDef_509 v) →
      f.degreeOf (Fin.last n) < s.degree → mvpolyAlgHomAevalDef_12 s.aux_sym_2463 f ∈ P → f = 0

def AuxNs5487 (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ aux_sym_5141 : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.AuxNs781 ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.auxDef_5703 * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      mvpolyAlgHomAevalDef_12 s.aux_sym_2463 Δ ^ N * mvpolyAlgHomAevalDef_12 s.aux_sym_2463 e ^ N ∈ Ideal.ofList (ρ ++ aux_sym_5141)) ∧
    mvpolyAlgHomAevalDef_12 s.aux_sym_2463 Δ ∉ Ideal.ofList (ρ ++ aux_sym_5141)

end AuxNs6050

def mvpolyIdealListDef : Prop :=
  AuxNs6066 →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : AuxNs2550, c.aux_sym_131 n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List AuxNs2550) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (AuxNs2550.aux_sym_131 n)) →
      ∃ cs : List AuxNs2550, cs.length = l.length ∧ (AuxNs2550.aux_decl_468 (cs.zip l)).aux_sym_131 n = f

def idealDef_96 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def mvpolyIdealDef_3 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def intermediateFieldFinsetSumDef : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def polyAlgHomSubfieldDef : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def mvpolyIdealDef_7 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : AuxNs6050 n, s.AuxNs38 P

def auxDef_1126 : Prop :=
  intermediateFieldFinsetSumDef → polyAlgHomSubfieldDef → mvpolyIdealDef_7

def mvpolyIdealDef_23 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : AuxNs6050 n), s.AuxNs38 P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def auxDef_10469 : Prop :=
  mvpolyFinsetSumDef_16 → mvpolyDef_176 → mvpolyIdealDef_23

def mvpolyIdealListDef_2 : Prop :=
  ∀ (n : ℕ) (ρ aux_sym_5141 : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ aux_sym_5141) → c = 0) →
    ∃ (s : AuxNs6050 n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.AuxNs5487 Δ ρ aux_sym_5141

def auxDef_6689 : Prop :=
  idealDef_96 → mvpolyIdealDef_3 → mvpolyIdealDef_7 → mvpolyIdealDef_23 →
    mvpolyIdealListDef_2

def idealListDef : Prop :=
  ∀ (n : ℕ) (ρ aux_sym_5141 : List AuxNs2550),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ aux_sym_5141).map (AuxNs2550.aux_sym_131 n)) → c = 0) →
    ∃ s : AuxNs2933, s.check n ρ aux_sym_5141 = true ∧
      (s.auxDef_7038 n).aux_sym_131 n ∉ Ideal.ofList ((ρ ++ aux_sym_5141).map (AuxNs2550.aux_sym_131 n))

def auxDef_9958 : Prop :=
  AuxNs6066 → mvpolyIdealListDef → mvpolyIdealListDef_2 → idealListDef

def auxDef_1073 : Prop :=
  AuxNs6066 → mvpolyIdealListDef → idealListDef → listDef_34

end aux_sym_5167.aux_sym_6953
