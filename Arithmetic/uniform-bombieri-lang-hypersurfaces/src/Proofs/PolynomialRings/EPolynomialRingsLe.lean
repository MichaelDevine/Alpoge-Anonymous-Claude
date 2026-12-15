import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GMvpolyPolySupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

open MvPolynomial AbelianHeightsNs446.G

noncomputable section

def IsPolynomialRingsLePred {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def IsPolynomialRingsLePred120 {n : ℕ} (z : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => z ≤ i.val

def IsPolynomialRingsLtPred94 (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

def IsAbsLtPred4 (z : ℕ) : Set (Fin 10) := {i | i.val < z}

def rho (δ : ℕ) : ℕ := δ ^ 10

@[irreducible] def ConvexMeasureNs86 (δ : ℕ) : ℕ := δ ^ 20000

def polynomialRingsDef_702 (δ : ℕ) : ℕ := δ ^ 28

def polynomialRingsDef_666 (δ : ℕ) : ℕ := δ ^ 27

def mvpolyPolyDef_1386 (δ : ℕ) : ℕ := 11 ^ 10 * rho δ

def IsMvpolyPolyCoeffNeZeroPred6 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ IsPolynomialRingsLePred j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def CombinatoricsGraphNs888 {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  IsMvpolyPolyCoeffNeZeroPred6 j m ∧ 0 < m.totalDegree

def wittSubspaceDef_454 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def IsMvpolyPolyLtPred6 {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def mvpolyPolyDef_302 {F : Type*} (y q : Fin 5 → F) : Fin 10 → F := Fin.append y q

def CoreArithmeticNs1322 (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → CombinatoricsGraphNs888 j (m j) ∧ (m j).totalDegree ≤ δ ∧ mvpolyPolySuppDef_6 (m j) ≤ 2 ^ (δ ^ 2)

def IsMvpolyPolyMvpolyLePred (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def IsMvpolyPolyPropPred234 {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ IsMvpolyPolyMvpolyLePred δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ CoreArithmeticNs1322 z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def ArtinGaloisNs1996 {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ IsPolynomialRingsLtPred94 z → CoreArithmeticNs2664 G (ConvexMeasureNs86 δ) → aeval ξ G ≠ 0

section ArtinGaloisNs2880

variable {MvpolyPolyStruct378 : Type*} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

def polynomialRingsDef_806 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) : Subalgebra ℚ MvpolyPolyStruct378 := Algebra.adjoin ℚ (η '' IsAbsLtPred4 z)

def polynomialRingsDef_314 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) : IntermediateField ℚ MvpolyPolyStruct378 :=
  IntermediateField.adjoin ℚ (η '' IsAbsLtPred4 z)

def IsMvpolyPolyAbsLtPred2 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) : IntermediateField ℚ MvpolyPolyStruct378 :=
  IntermediateField.adjoin ℚ (η '' {i | i.val + 1 < z})

def mvpolyPolyMvpolyDef_70 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) : Fin 5 → MvpolyPolyStruct378 :=
  fun i => aeval η (lam (Fin.castAdd 5 i))

def mvpolyPolyMvpolyDef_294 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) : Fin 5 → MvpolyPolyStruct378 :=
  fun i => aeval η (lam (Fin.natAdd 5 i))

def mvpolyPolyMvpolyDef_136 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) : MvpolyPolyStruct378 :=
  mvpolyPolyMvpolyDef_294 lam η 0 - mvpolyPolyMvpolyDef_70 lam η 0

def IsMvpolyPolyPropPred194 {F : Type*} [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) : Prop :=
  IntermediateField.adjoin ℚ (Set.range η) = ⊤ ∧
    AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1) ∧
    (∀ i, IsIntegral (polynomialRingsDef_806 z η) (η i)) ∧
    (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) ∧
    FiniteDimensional (polynomialRingsDef_314 z η) MvpolyPolyStruct378 ∧ Module.finrank (polynomialRingsDef_314 z η) MvpolyPolyStruct378 ≤ rho δ ∧
    ∀ G : MvPolynomial (Fin 10) ℚ, aeval η G = 0 → aeval ξ G = 0

def TorusFourierNs6 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10) : Prop :=
  ∀ j : Fin 10, j.val < z → d (η j) = if j = i then 1 else 0

def CoreArithmeticNs182 (z : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 10) ℤ :=
  ∏ j ∈ IsPolynomialRingsLePred120 z, pderiv j (m j)

def sumDef_606 (z : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) : MvpolyPolyStruct378 :=
  aeval η (CoreArithmeticNs182 z m) * aeval (mvpolyPolyMvpolyDef_70 lam η) (MatrixLinearNs90 ℤ) * aeval (mvpolyPolyMvpolyDef_294 lam η) (MatrixLinearNs90 ℤ)

def MatrixLinearNs718 (z δ : ℕ) (lam m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (k : ℕ) : Set MvpolyPolyStruct378 :=
  {φ | ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 30 * δ * k ∧ φ = aeval η G / sumDef_606 z lam m η ^ k}

end ArtinGaloisNs2880

def mvpolyPolyDef_290 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.castAdd 5 i)

def mvpolyPolyDef_1216 (i : Fin 5) : MvPolynomial (Fin 10) ℤ := X (Fin.natAdd 5 i)

def mvpolyPolySumDef_6 (μ : ℕ) (i : Fin 5) : MvPolynomial (Fin 10) ℤ :=
  (μ.factorial : MvPolynomial (Fin 10) ℤ) * mvpolyPolyDef_1216 i -
    ∑ j ∈ Finset.range (μ + 1), ((μ.factorial / j.factorial : ℕ) : MvPolynomial (Fin 10) ℤ) *
      bind₁ mvpolyPolyDef_290 ((D ℤ)^[j] (X i)) * (mvpolyPolyDef_1216 0 - mvpolyPolyDef_290 0) ^ j

def IsMvpolyPolyTotDegExistsPred6 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ IsPolynomialRingsLePred j →
    ∀ (L : Type) [Field L] [CharZero L] (convexMeasureDef_642 : L) (l1 : Fin n → L),
      (convexMeasureDef_642 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          convexMeasureDef_642 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          IsMvpolyPolyCoeffNeZeroPred6 j (bind₁ (wittSubspaceDef_454 j c) G)

def IsMvpolyPolyTotDegLePred10 : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (wittSubspaceDef_454 j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (IsMvpolyPolyLtPred6 j c) H).totalDegree = H.totalDegree ∧
    mvpolyPolySuppDef_6 (bind₁ (wittSubspaceDef_454 j c) H) ≤ mvpolyPolySuppDef_6 H * (b + 1) ^ H.totalDegree ∧
    mvpolyPolySuppDef_6 (bind₁ (IsMvpolyPolyLtPred6 j c) H) ≤ mvpolyPolySuppDef_6 H * (b + 1) ^ H.totalDegree ∧
    bind₁ (wittSubspaceDef_454 j c) (bind₁ (IsMvpolyPolyLtPred6 j c) H) = H ∧
    bind₁ (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (IsMvpolyPolyCoeffNeZeroPred6 j' H → IsMvpolyPolyCoeffNeZeroPred6 j' (bind₁ (wittSubspaceDef_454 j c) H)) ∧
        pderiv j' (bind₁ (wittSubspaceDef_454 j c) H) = bind₁ (wittSubspaceDef_454 j c) (pderiv j' H)

def EuclideanPlaneR2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsMvpolyPolyPropPred234 x z δ ξ lam mu m ∧ ArtinGaloisNs1996 z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → mvpolyPolySuppDef_6 (m j) ≤ 2 ^ δ) ∧
          ∀ i, mvpolyPolySuppDef_6 (lam i) ≤ 2 ^ δ ∧ mvpolyPolySuppDef_6 (mu i) ≤ 2 ^ δ

def MvpolyPolyStruct374 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ), 1024 ≤ δ → IsMvpolyPolyPropPred234 x z δ ξ lam mu m →
      ∃ (MvpolyPolyStruct378 : Type) (_ : Field MvpolyPolyStruct378) (_ : CharZero MvpolyPolyStruct378) (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η

def MvpolyPolyStruct120 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (j : Fin 10) (c : Fin 10 → ℕ), j.val < z → IsMvpolyPolyPropPred194 z δ ξ m η →
      IsMvpolyPolyPropPred194 z δ (fun i => aeval ξ (IsMvpolyPolyLtPred6 j c i)) (fun i => bind₁ (wittSubspaceDef_454 j c) (m i))
        (fun i => aeval η (IsMvpolyPolyLtPred6 j c i))

def IsMvpolyPolyCoeffLePred18 : Prop :=
  ∀ (n z0 T' ω CoreArithmeticNs646 : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℚ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℚ),
    (∀ j : Fin n, z0 ≤ j.val → CombinatoricsGraphNs888 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ CoreArithmeticNs646) →
    T' * (∏ j ∈ IsPolynomialRingsLePred120 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (CoreArithmeticNs646 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    ∃ v : I → ℚ, v ≠ 0 ∧ ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℚ),
      (∀ j i, ((A j).coeff i).totalDegree ≤ CoreArithmeticNs646 + ω * i) ∧
      ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, A j * Rel j).coeff i = 0

def IsMvpolyPolySuppLePred10 : Prop :=
  ∀ (n z0 T' ω CoreArithmeticNs646 h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (I : Type) [Fintype I]
    (Ψ : I → MvPolynomial (Fin n) ℤ),
    (∀ j : Fin n, z0 ≤ j.val → CombinatoricsGraphNs888 j ((Rel j).coeff 0)) →
    (∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i) →
    (∀ ι, (Ψ ι).totalDegree ≤ CoreArithmeticNs646) →
    (∀ ι, mvpolyPolySuppDef_6 (Ψ ι) ≤ 2 ^ h) →
    (∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, mvpolyPolySuppDef_6 ((Rel j).coeff i) ≤ 2 ^ h) →
    T' * (∏ j ∈ IsPolynomialRingsLePred120 (n := n) z0, ((Rel j).coeff 0).totalDegree) * (CoreArithmeticNs646 + ω * T' + 1) ^ z0 <
      Fintype.card I →
    let ArtinGaloisStruct252 := Fintype.card I + n * T' * (CoreArithmeticNs646 + ω * T' + 1) ^ n
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ (ArtinGaloisStruct252 * (2 * h + ArtinGaloisStruct252))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ CoreArithmeticNs646 + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤ 2 ^ (ArtinGaloisStruct252 * (2 * h + ArtinGaloisStruct252))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ IsPolynomialRingsLePred120 (n := n) z0, A j * Rel j).coeff i = 0

@[irreducible] def polynomialRingsDef_1036 (z δ γ : ℕ) : ℕ := (mvpolyPolyDef_1386 δ * γ + 1) ^ z * (mvpolyPolyDef_1386 δ + 1) + 10 * (δ ^ 14 * γ + 1) ^ 10

@[irreducible] def IsWittSubspaceExistsPred74 (z δ γ β : ℕ) : ℕ := 2 ^ (polynomialRingsDef_1036 z δ γ * (2 * (β * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ γ))

def IsMvpolyPolyCoeffExistsPred : Prop :=
  ∀ (z δ γ β : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (u v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → CoreArithmeticNs1322 z δ m →
    u.totalDegree ≤ γ → v.totalDegree ≤ γ → mvpolyPolySuppDef_6 u ≤ 2 ^ β → mvpolyPolySuppDef_6 v ≤ 2 ^ β →
      ∃ b : Fin (mvpolyPolyDef_1386 δ + 1) → MvPolynomial (Fin 10) ℤ, (∃ i, b i ≠ 0) ∧
        (∀ i, (b i).vars ⊆ IsPolynomialRingsLtPred94 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (IsWittSubspaceExistsPred74 z δ γ β : ℤ)) ∧
        ∃ A : Fin 10 → MvPolynomial (Fin 10) ℤ, (∀ j, (A j).totalDegree ≤ δ ^ 14 * γ) ∧
          ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), b i * u ^ (mvpolyPolyDef_1386 δ - i.val) * v ^ i.val = ∑ j ∈ IsPolynomialRingsLePred120 z, A j * m j

def MvpolyPolyTotDegStruct38 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ γ β : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (v : MvPolynomial (Fin 10) ℤ),
    z ≤ 10 → 1024 ≤ δ → 1 ≤ γ → 1 ≤ β → CoreArithmeticNs1322 z δ m → IsMvpolyPolyPropPred194 z δ ξ m η →
    v.totalDegree ≤ γ → mvpolyPolySuppDef_6 v ≤ 2 ^ β → aeval η v ≠ 0 →
      ∃ b : Fin (mvpolyPolyDef_1386 δ + 1) → MvPolynomial (Fin 10) ℤ, b 0 ≠ 0 ∧
        (∀ i, (b i).vars ⊆ IsPolynomialRingsLtPred94 z ∧ (b i).totalDegree ≤ δ ^ 14 * γ ∧
          ∀ mon, |(b i).coeff mon| ≤ (IsWittSubspaceExistsPred74 z δ γ β : ℤ)) ∧
        ∑ i : Fin (mvpolyPolyDef_1386 δ + 1), aeval η (b i) * aeval η v ^ i.val = 0

def MvpolyPolyTotDegStruct18 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ γ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (v : MvPolynomial (Fin 10) ℤ) (w : Fin 10), w.val + 1 = z →
    1024 ≤ δ → 1 ≤ γ → CoreArithmeticNs1322 z δ m → IsMvpolyPolyPropPred194 z δ ξ m η →
    v.totalDegree ≤ γ → aeval η v ≠ 0 →
    ∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
      nu (aeval η v) ≤ (((δ ^ 24 * γ : ℕ) : ℤ) : WithTop ℤ)

def PolynomialRingsStruct62 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsWittSubspacePropPred56 (κ := κ) s v π →
    ∀ p : Polynomial κ, Irreducible p → 0 < v (Polynomial.aeval s p) →
      v (Polynomial.aeval s p) ≤
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def MvpolyPolyStruct192 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (y q : Fin 5 → F), CoreArithmeticNs3170 y → CoreArithmeticNs3170 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m → ArtinGaloisNs1996 z δ ξ →
    ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378), IsMvpolyPolyPropPred194 z δ ξ m η →
      aeval (mvpolyPolyMvpolyDef_70 lam η) (abelianHeightsDef_526 ℤ) = 0 ∧ aeval (mvpolyPolyMvpolyDef_294 lam η) (abelianHeightsDef_526 ℤ) = 0 ∧ mvpolyPolyMvpolyDef_136 lam η ≠ 0 ∧
        aeval (mvpolyPolyMvpolyDef_70 lam η) (MatrixLinearNs90 ℤ) ≠ 0 ∧ aeval (mvpolyPolyMvpolyDef_294 lam η) (MatrixLinearNs90 ℤ) ≠ 0 ∧ aeval η (CoreArithmeticNs182 z m) ≠ 0

def MvpolyPolyStruct382 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378),
    IsMvpolyPolyPropPred194 z δ ξ m η → ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378, TorusFourierNs6 z η d i

def MvpolyPolyTotDegStruct34 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378)
    (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10),
    1 ≤ δ → CoreArithmeticNs1322 z δ m → IsMvpolyPolyPropPred194 z δ ξ m η → aeval η (CoreArithmeticNs182 z m) ≠ 0 → i.val < z → TorusFourierNs6 z η d i →
      ∀ j : Fin 10, ∃ G : MvPolynomial (Fin 10) ℚ, G.totalDegree ≤ 10 * δ ∧
        aeval η (CoreArithmeticNs182 z m) * d (η j) = aeval η G

def MvpolyPolyStruct368 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378),
    1 ≤ δ → IsMvpolyPolyMvpolyLePred δ lam mu → CoreArithmeticNs1322 z δ m → IsMvpolyPolyPropPred194 z δ ξ m η → sumDef_606 z lam m η ≠ 0 →
      (∀ k, (0 : MvpolyPolyStruct378) ∈ MatrixLinearNs718 z δ lam m η k ∧
        ∀ φ ψ, φ ∈ MatrixLinearNs718 z δ lam m η k → ψ ∈ MatrixLinearNs718 z δ lam m η k →
          φ + ψ ∈ MatrixLinearNs718 z δ lam m η k ∧ -φ ∈ MatrixLinearNs718 z δ lam m η k) ∧
      (∀ k k' φ ψ, φ ∈ MatrixLinearNs718 z δ lam m η k → ψ ∈ MatrixLinearNs718 z δ lam m η k' → φ * ψ ∈ MatrixLinearNs718 z δ lam m η (k + k')) ∧
      (∀ k k', k ≤ k' → MatrixLinearNs718 z δ lam m η k ⊆ MatrixLinearNs718 z δ lam m η k') ∧
      (∀ (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10), i.val < z → TorusFourierNs6 z η d i →
        ∀ k φ, φ ∈ MatrixLinearNs718 z δ lam m η k → d φ ∈ MatrixLinearNs718 z δ lam m η (k + 2))

def MvpolyPolyStruct22 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (z δ : ℕ)
    (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10),
    w.val + 1 = z → 1024 ≤ δ → IsMvpolyPolyMvpolyLePred δ lam mu → CoreArithmeticNs1322 z δ m → IsMvpolyPolyPropPred194 z δ ξ m η →
    sumDef_606 z lam m η ≠ 0 →
    ∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
      ∀ φ ∈ MatrixLinearNs718 z δ lam m η 20, φ ≠ 0 →
        ((-(polynomialRingsDef_666 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((polynomialRingsDef_666 δ : ℕ) : ℤ) : WithTop ℤ)

def MvpolyPolyStruct296 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]
    (η : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378),
    1024 ≤ δ → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m → IsMvpolyPolyPropPred194 z δ ξ m η →
    (∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i) →
    (∀ i : Fin 10, i.val < z → d i (mvpolyPolyMvpolyDef_70 lam η 0) = 0) →
      affineHeight (y 0) ≤ (ConvexMeasureNs86 δ : ℝ)

end

end AbelianHeightsNs446.E
