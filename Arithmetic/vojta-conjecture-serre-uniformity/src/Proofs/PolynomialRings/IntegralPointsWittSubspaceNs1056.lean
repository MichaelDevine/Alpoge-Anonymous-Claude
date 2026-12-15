import Proofs.LinearRecurrence.IntegralPointsZmodEqMeasurable

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial IntermediateField Module

abbrev WittSubspaceNs1056 := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def MatrixLinearNs724 : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* WittSubspaceNs1056) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → WittSubspaceNs1056, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def IsMvpolyPolyAbsExistsPred24 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure PolyCoeffNatDegStruct (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* WittSubspaceNs1056) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap WittSubspaceNs1056[X] (RatFunc WittSubspaceNs1056) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin WittSubspaceNs1056
    (Set.range fun j => algebraMap WittSubspaceNs1056[X] (RatFunc WittSubspaceNs1056) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def IsPolynomialRingsExistsPred270 {E : Type} [Field E] (i : E →+* WittSubspaceNs1056) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : WittSubspaceNs1056, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : WittSubspaceNs1056) * u ^ e = ((A j).map i).eval u

def IsFinrankCoeffNatDegExistsPred {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def IsSumExistsPred46 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    Sized2 f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def CombinatoricsGraphNs38 : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom WittSubspaceNs1056) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def IsMvpolyPolyDerivEqZeroPred6 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def CoreArithmeticNs524 (A B Q : WittSubspaceNs1056[X]) : Set (Option WittSubspaceNs1056) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def NcardCoeffNatDegStruct (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* WittSubspaceNs1056) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (CoreArithmeticNs524 (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap WittSubspaceNs1056[X] (RatFunc WittSubspaceNs1056) (P.map i) / algebraMap WittSubspaceNs1056[X] (RatFunc WittSubspaceNs1056) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin WittSubspaceNs1056 {r A, r B} = ⊤

def IsArtinGaloisIffPred : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), NcardCoeffNatDegStruct f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* WittSubspaceNs1056) (e : ℕ) (A : Fin 2 → E[X]),
      PolyCoeffNatDegStruct f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def IsMvpolyPolyDerivExistsPred32 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* WittSubspaceNs1056) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom WittSubspaceNs1056) f) →
    PolyCoeffNatDegStruct f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    IsPolynomialRingsExistsPred270 i e A z

def IsMvpolyPolyIrredExistsPred8 : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* WittSubspaceNs1056) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom WittSubspaceNs1056) f) →
    PolyCoeffNatDegStruct f i δ e L A → PolyCoeffNatDegStruct f i' δ e L' A' → ∃ α β : WittSubspaceNs1056, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def PolynomialRingsNs70 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* WittSubspaceNs1056) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom WittSubspaceNs1056) f) → PolyCoeffNatDegStruct f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], PolyCoeffNatDegStruct f (algebraMap ℚ WittSubspaceNs1056) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* WittSubspaceNs1056) (A' : Fin 2 → E'[X]),
      PolyCoeffNatDegStruct f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ IsFinrankCoeffNatDegExistsPred e A'
def AbelianHeightsNs386 : Prop := IsMvpolyPolyIrredExistsPred8 → PolynomialRingsNs70

def IsMvpolyPolyEqPred122 : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  PolyCoeffNatDegStruct f (algebraMap ℚ WittSubspaceNs1056) δ 0 L A → IsPolynomialRingsExistsPred270 (algebraMap ℚ WittSubspaceNs1056) 0 A z → IsMvpolyPolyAbsExistsPred24 f z ((δ + 2) ^ 30 * (L + 1))

def IsMvpolyPolyAbsLePred6 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  PolyCoeffNatDegStruct f (algebraMap ℚ WittSubspaceNs1056) δ e L A → IsPolynomialRingsExistsPred270 (algebraMap ℚ WittSubspaceNs1056) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def SchemesCurvesNs798 (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def IsMvpolyPolyEqPred54 : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* WittSubspaceNs1056) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), PolyCoeffNatDegStruct f i δ e L A → IsFinrankCoeffNatDegExistsPred e A → IsPolynomialRingsExistsPred270 i e A z →
    SchemesCurvesNs798 f z δ ((δ + 2) ^ 20 * (L + 1))

def IsPolynomialRingsExistsPred78 : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def IsMvpolyPolyEqPred86 : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), SchemesCurvesNs798 f z δ k →
  IsMvpolyPolyAbsExistsPred24 f z ((δ + 2) ^ 10 * (k + 1))
def IsPolynomialRingsEqPred1362 : Prop := IsPolynomialRingsExistsPred78 → IsMvpolyPolyEqPred86

def TensorLiouvilleLocalNs : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), Sized2 f δ H →
  MvPolynomial.eval z f = 0 → IsMvpolyPolyAbsExistsPred24 f z (zmod_eq_of_measurable_lem δ H)
def IsMvpolyPolyIrredExistsPred12 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom WittSubspaceNs1056) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    NcardCoeffNatDegStruct f δ ((δ + 2) ^ 200 * (H + 1))
def WittSubspaceNs1152 : Prop := IsMvpolyPolyIrredExistsPred12 → IsSumExistsPred46 → CombinatoricsGraphNs38 → IsMvpolyPolyDerivEqZeroPred6 → IsArtinGaloisIffPred → IsMvpolyPolyDerivExistsPred32 → PolynomialRingsNs70 →
  IsMvpolyPolyEqPred122 → IsMvpolyPolyAbsLePred6 → IsMvpolyPolyEqPred54 → IsMvpolyPolyEqPred86 → TensorLiouvilleLocalNs
def PolynomialRingsStruct400 : Prop := TensorLiouvilleLocalNs → IsMvpolyPolyAbsEqZeroPred12 ∧ IsMvpolyPolyAbsExistsPred36
def IsPolynomialRingsEqPred800 : Prop := IsMvpolyPolyAbsExistsPred36 → IsComputableExistsPred116

end Arithmetic2.IntegralPoints
