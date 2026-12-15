import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphExists
import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section
namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)

def ArtinGaloisNs758 (t : F) : Prop := IsCombinatoricsGraphExistsPred26 S.polynomial_rings_lt_lem_158 t ∧ ∀ g, S.polynomial_rings_lt_lem_158 (D g * t) ≤ S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)
def IsCoreArithmeticExistsPred284 (X : Set S.Dir) : Prop := ∃ t, ArtinGaloisNs758 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t) →
  ∀ d, IsPolynomialRingsIffPred48 (S.w d g) - 1 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) ∧ (0 ≤ IsPolynomialRingsIffPred48 (S.w d g) → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (D g))) ∧
    (d ∈ X → IsPolynomialRingsIffPred48 (S.w d g) ≤ IsPolynomialRingsIffPred48 (S.w d (D g)))
def IsCoreArithmeticExistsPred272 (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)
def IsCoreArithmeticExistsPred486 (q : F → F) (sum_eq_lem_2612 : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, Place K v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ sum_eq_lem_2612, IsPolynomialRingsIffPred48 (S.w d g) = IsPolynomialRingsIffPred48 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure CombinatoricsGraphNs340 (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → CoreArithmeticNs212 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, CombinatoricsGraphStruct30 ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ IsCoreArithmeticExistsPred272 (S x) (q x d) base d ∨
    IsCoreArithmeticExistsPred486 (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), IsPolynomialRingsIffPred48 ((S e'.1).w e'.2 g) = -IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      matrixLinearDef_900 ((S e'.1).w e'.2 g) = matrixLinearDef_900 ((S e.1).w e.2 g) - len * IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  IsSumPrimeExistsPred2 : ∀ x, Set (S x).Dir
  height : V → ℕ
  prop_fld_2232 : ∀ x, IsCoreArithmeticExistsPred284 (S x) (IsSumPrimeExistsPred2 x)
  side : ∀ e e', Edge e e' → e.2 ∈ IsSumPrimeExistsPred2 e.1 ∨ (IsSumPrimeExistsPred2 e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, Place K v → (∃ g ∈ base, IsPolynomialRingsIffPred48 (v g) ≠ 0) →
    ∃ x d, CoreArithmeticNs2162 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def IsCoreArithmeticEqPred1530 : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (CombinatoricsGraphNs340 D base T)

def IsCoreArithmeticEqPred2006 : Prop := ConvexMeasureNs16 fun p _ _ _ _ D => p = 2 → IsDerivNormExistsPred D ∧ IsCoreArithmeticEqPred1530 D

end Arithmetic2.LevelSeven
