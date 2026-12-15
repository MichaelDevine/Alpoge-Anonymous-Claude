module
public import Proofs.PolynomialRings.LogCotangentSubmodulePrimeSubmodule
public import Proofs.WittSubspace.LogCotangentIntegralAt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial Pointwise

structure MatrixLinearNs708 : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : Homogeneous2 ρ
  ω : PolynomialRingsNs1216 ρ
  G : ω.PolynomialRingsNs1508
  spanning : ω.IsMvpolyPolySumExistsPred
  closed : ω.Closed2
  E : Type
  [artin_galois_le_lem_1556 : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] MatrixLinearNs708.field MatrixLinearNs708.numberField MatrixLinearNs708.artin_galois_le_lem_1556 MatrixLinearNs708.algebra MatrixLinearNs708.closure

def MatrixLinearNs18 {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def IsPolyPolyExistsPred (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def IsNormLePred4 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def IsArtinGaloisPropPred74 {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace MatrixLinearNs708
variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def arithmeticAction (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.CoreArithmeticNs62 S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.CoreArithmeticNs62 S.E →+ S.G.CoreArithmeticNs62 K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def artinGaloisDef_1510 (D : Derivation S.E K K) (P : S.G.CoreArithmeticNs62 K) (a : Fin S.ω.g) : K :=
  S.G.sum_eq_lem_32 S.homogeneous a (D.restrictScalars S.k) P

def CoreArithmeticNs18 (P : S.G.CoreArithmeticNs62 K) : Prop :=
  ∃ o ξ, S.ω.IsAbelianHeightsEqZeroPred8 o ξ ∧ P.ConvexMeasureNs74 ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def abelianHeightsDef_224 (P : S.G.CoreArithmeticNs62 K) : Set (S.G.CoreArithmeticNs62 S.E) := {p | P.Specialises S.E p}

def artinGaloisDef_1462 (P : S.G.CoreArithmeticNs62 K) : AddSubgroup (S.G.CoreArithmeticNs62 S.E) := AddAction.stabilizer (S.G.CoreArithmeticNs62 S.E) (S.abelianHeightsDef_224 P)

def IsMvpolyPolyEqZeroPred46 (A : Set (S.G.CoreArithmeticNs62 S.E)) (δ : S.G.CoreArithmeticNs62 K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def IsMvpolyPolyEqZeroPred34 (P : S.G.CoreArithmeticNs62 K) (A : Set (S.G.CoreArithmeticNs62 S.E)) : Prop := A ⊆ S.abelianHeightsDef_224 P ∧ S.IsMvpolyPolyEqZeroPred46 A P

def CoreArithmeticNs3258 (P : S.G.CoreArithmeticNs62 K) (δ : S.G.CoreArithmeticNs62 L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.artinGaloisDef_1510 D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.artinGaloisDef_1510 D δ a = 0

def PolynomialRingsNs1150 (H₀ H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ MatrixLinearNs18 H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.CoreArithmeticNs62 K₀), S.CoreArithmeticNs18 Z ∧ S.abelianHeightsDef_224 Z = H₀

def CoreArithmeticNs148 (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.CoreArithmeticNs62 S.E) : Prop := ∃ x, p.ConvexMeasureNs74 x ∧ S.CoreArithmeticNs148 O x

def CoreArithmeticNs22 (O : ValuationSubring S.E) (p q : S.G.CoreArithmeticNs62 S.E) : Prop :=
  ∃ x y, p.ConvexMeasureNs74 x ∧ q.ConvexMeasureNs74 y ∧ S.CoreArithmeticNs148 O x ∧ ∀ l, O.valuation (x l - y l) < 1

def ArtinGaloisNs3078 (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.CoreArithmeticNs62 S.E) x y, p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → S.CoreArithmeticNs148 O x → S.CoreArithmeticNs148 O y →
      ∃ j, S.CoreArithmeticNs148 O fun l => aeval (Sum.elim x y) (S.G.law j l)

end MatrixLinearNs708
end Corollaries.LogCotangent
