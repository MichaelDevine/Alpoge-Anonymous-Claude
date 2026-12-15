import Proofs.SchemesCurves.TorsionPointsMatrixLinearNs1734
import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open MatrixLinearNs2372 (artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open Fintype (card)

abbrev IsDiffDerivNormLePred (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev PolynomialRingsNs1702 {F : Type} [Field F] (i : F →+* Algebraic2) (G : IsDiffDerivNormLePred F) : Type := CategoryTheory.Over.mk (specMap i) ⟶ G.X
abbrev IsPolynomialRingsExistsPred124 (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev CoreArithmeticNs92 (K : Ground) : Type := Algebraic2 ≃ₐ[K] Algebraic2
def IsMatrixInjIffPred {α C : Type} [Group C] (t : IsPolynomialRingsExistsPred124 α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* Algebraic2} {G H : IsDiffDerivNormLePred F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G)) (t' : IsPolynomialRingsExistsPred124 κ (PolynomialRingsNs1702 i H))
def CombinatoricsGraphNs978 (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (IsAbsPropPred2 (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, CombinatoricsGraphNs978 t t' f a ∧ ∀ δ, AbelianHeightsNs216 a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, CombinatoricsGraphNs978 t t' f a
  ext : ∀ f f' a, CombinatoricsGraphNs978 t t' f a → CombinatoricsGraphNs978 t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : Ground}
structure MatrixLinearNs718 (A : AbelianVariety K) (g : ℕ) where
  L : WittSubspaceNs1120 (CoreArithmeticNs92 K) (artinGaloisDef_1040 g)
  t : IsPolynomialRingsExistsPred124 (artinGaloisDef_1040 g) (CoreArithmeticNs1034 A)
  IsMatrixMatrixExistsPred12 : IsMatrixInjIffPred t
  law : ∀ s n p, arithmeticAction s (t n (ofAdd p)) = t n (ofAdd (matrix_linear_exists_lem_470 n (L.ρ s) *ᵥ p))
variable {A : AbelianVariety K} {g : ℕ}
def IsSchemesCurvesEqPred360 (u : CoreArithmeticNs1034 A ≃* PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def MatrixLinearNs718.up (Φ : MatrixLinearNs718 A g) (u : CoreArithmeticNs1034 A ≃* PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A)) : IsPolynomialRingsExistsPred124 (artinGaloisDef_1040 g) (PolynomialRingsNs1702 (RingHom.id _) (IsPolynomialRingsExistsPred102 A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def TensorRestricts (e : Algebraic2 →+* ℂ) {k : AlgClosureLoc10} (r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def ConvexMeasureNs106 (P : ∀ {K : Ground} [NumberField K], AbelianVariety K → AbelianVariety K → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A B : AbelianVariety K), P A B

def TensorLiouvilleNs96 : Prop := ConvexMeasureNs106 fun A _ => ∃ u, IsSchemesCurvesEqPred360 (A := A) u
def CoreArithmeticNs1856 : Prop := ∀ (K : Ground) (e : Algebraic2 →+* ℂ) (k : AlgClosureLoc10), (∀ x : K, e x ∈ k) → ∃ r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K, TensorRestricts e r
def MatrixStruct92 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic2) (G : IsDiffDerivNormLePred F) (t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), IsMatrixInjIffPred t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → IsSchemesCurvesExistsPred154 G O
def CoreArithmeticNs3928 : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* Algebraic2)
  (G H : IsDiffDerivNormLePred F) (t : IsPolynomialRingsExistsPred124 α (PolynomialRingsNs1702 i G)) (t' : IsPolynomialRingsExistsPred124 κ (PolynomialRingsNs1702 i H)) U X Y, IsMatrixInjIffPred t → IsMatrixInjIffPred t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, AbelianHeightsNs216 a δ) → ∃ a ∈ U, ∃ δ ≤ X, AbelianHeightsNs216 a δ) → MatrixLinearExpansionNs i G H Y
def IsSchemesCurvesEqPred52 : Prop := ConvexMeasureNs106 fun A B => ∀ g g' (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → CoreArithmeticNs1952 Φ.L Φ'.L X → CoreArithmeticNs3080 X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → TensorLiouvilleNs146 Φ.L X → TensorLiouvilleNs8 X A)
def IsSchemesCurvesEqPred328 : Prop := ConvexMeasureNs106 fun A _ => ∀ g (Φ : MatrixLinearNs718 A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → MatrixLinearGenNs Φ.L X → IsPrimeExistsPred102 X A
def IsSchemesCurvesLePred22 : Prop := ConvexMeasureNs106 fun {K} _ A _ => ∀ e g (Φ : MatrixLinearNs718 A g) (k : AlgClosureLoc10) (r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K) c X Y, TensorRestricts e r → IsCoreArithmeticEqPred1126 c →
  X ^ card (artinGaloisDef_1040 g) ≤ Y → WittSubspaceNs24 (Φ.L.tensorLiouvilleDef_10 r) c X → IsNcardAbsLePred18 Y A
def CombinatoricsGraphNs588 : Prop := ConvexMeasureNs106 fun A _ => ∀ (_ : MatrixLinearNs718 A A.primeSpectrumDef_2) X, IsNcardAbsLePred18 X A → IsPrimeExistsPred132 X A

end TorsionPoints
