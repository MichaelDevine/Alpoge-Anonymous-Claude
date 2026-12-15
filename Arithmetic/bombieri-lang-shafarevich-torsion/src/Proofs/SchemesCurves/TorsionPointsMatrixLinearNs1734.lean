import Proofs.MatrixLinear.TorsionPointsBound
import Proofs.SchemesCurves.AbelianSettingAlgebraic2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev MatrixLinearNs1734 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* Algebraic2) (G H : Grp (Over (Spec (.of F))))

def IsSchemesCurvesExistsPred154 (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def MatrixLinearExpansionNs (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev IsPolynomialRingsExistsPred102 : Grp (Over (Spec (.of Algebraic2))) := (Over.pullback (specMap (algebraMap K Algebraic2))).mapGrp.obj A.toGrp

abbrev CoreArithmeticNs1034 : Type := A.CoreArithmeticNs62 (algebraMap K Algebraic2)

variable {A} in
def arithmeticAction (s : Algebraic2 ≃ₐ[K] Algebraic2) (P : CoreArithmeticNs1034 A) : CoreArithmeticNs1034 A :=
  (Over.homMk (specMap (s : Algebraic2 →+* Algebraic2)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic2)) ⟶ Over.mk (specMap (algebraMap K Algebraic2))) ≫ P

variable {A B} in
def IsSchemesCurvesEqPred118 (n : ℕ) (φ : CoreArithmeticNs1034 A → CoreArithmeticNs1034 B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM (x : Algebraic2) : Prop := ∃ y, ∀ e : Algebraic2 →+* ℂ, e y = starRingEnd ℂ (e x)

def IsSchemesCurvesEqPred96 : Prop := MatrixLinearExpansionNs (algebraMap K Algebraic2) A.toGrp B.toGrp X ∧ MatrixLinearExpansionNs (RingHom.id _) (IsPolynomialRingsExistsPred102 A) (IsPolynomialRingsExistsPred102 B) X

def CoreArithmeticNs3080 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : CoreArithmeticNs1034 A → CoreArithmeticNs1034 B, IsSchemesCurvesEqPred118 n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction s P) = arithmeticAction s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : CoreArithmeticNs1034 A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def IsPrimeExistsPred102 : Prop := ∀ n ≠ 0, ∀ H : Subgroup (CoreArithmeticNs1034 A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, arithmeticAction s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : CoreArithmeticNs1034 A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : CoreArithmeticNs1034 A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def TensorLiouvilleNs8 : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : CoreArithmeticNs1034 A → CoreArithmeticNs1034 A, IsSchemesCurvesEqPred118 n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : CoreArithmeticNs1034 A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic2 ≃ₐ[K] Algebraic2), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (arithmeticAction · P)).prod

def IsNcardAbsLePred18 : Prop :=
  {P : CoreArithmeticNs1034 A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.CoreArithmeticNs62 (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def IsPrimeExistsPred132 : Prop := A.primeSpectrumDef_2 ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic2 ≃ₐ[K] Algebraic2, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : CoreArithmeticNs1034 A, P ^ l = 1 → arithmeticAction (s ^ l ^ k) P = P) → l ≤ X

def IsFinrankCardExistsPred10 : Prop := ∀ g d, ∃ S : Finset (Subring (MatrixLinearNs1734 g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 = g →
    (∃ R ∈ S, IsSchemesCurvesExistsPred154 (IsPolynomialRingsExistsPred102 A) R) ∧ ∃ R ∈ S, IsSchemesCurvesExistsPred154 A.toGrp R

def IsFinrankCardExistsPred6 : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (MatrixLinearNs1734 g ℚ) × MatrixLinearNs1734 g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, SchemesCurvesNs262 (bound g d) x) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 = g → ∀ σ,
    (∃ Λ, A.IsDiffOnDiffContExistsPred σ Λ) ∧ ∀ Λ, A.IsDiffOnDiffContExistsPred σ Λ → ∃ P j E, LinearRecurrenceNs4 Λ P j ∧ IsMatrixMatrixEqPred j E ∧ (submoduleMatrixAbsDef j, E) ∈ S

def PolynomialRingsNs24 : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.primeSpectrumDef_2 ≤ g →
  B.primeSpectrumDef_2 ≤ g → IsSchemesCurvesEqPred96 (bound g d) A B ∧ CoreArithmeticNs3080 (bound g d) A B ∧ IsPrimeExistsPred102 (bound g d) A ∧ TensorLiouvilleNs8 (bound g d) A ∧
    IsNcardAbsLePred18 (bound g d) A ∧ IsPrimeExistsPred132 (bound g d) A

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints
