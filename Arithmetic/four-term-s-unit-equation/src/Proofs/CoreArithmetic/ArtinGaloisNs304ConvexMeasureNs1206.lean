import Proofs.ArtinGalois.ArtinGaloisNs304MatrixLinearNs232

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def MatrixLinearNs52.ConvexMeasureNs1206 : Prop := ∀ i, ∃ η Φ, ArtinGaloisNs90 (A.z i) (A.c i) η Φ ∧ (A.H i).toCoreArithmeticNs228.MatrixLinearNs364 η ∧ MatrixLinearNs1334 (A.z i) (A.c i) η
def MatrixLinearNs52.ConvexMeasureNs108 (s : A.I × K) (w : Valuation F Γ) : Prop := (ArtinGaloisNs846 (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (IsPolynomialRingsIffPred48 (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, ConvexMeasureNs1540 (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def MatrixLinearNs52.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := IsPolynomialRingsIffPred48 (w (A.z s.1 - ι s.2)) - IsPolynomialRingsIffPred48 (w (D (A.z s.1)))
def MatrixLinearNs52.IsFinrankNatDegLePred (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, ArtinGaloisNs846 (A.c s.1) b ∧ ∀ g ∈ base, IsPolynomialRingsIffPred48 ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ IsPolynomialRingsIffPred48 (w g)
def MatrixLinearNs52.IsCoreArithmeticExistsPred140 (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ArtinGaloisNs846 (A.c s.1) s.2 ∧ ∀ g ∈ T,
  IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure CoreArithmeticCatNs (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → CoreArithmeticNs212 p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  convex_measure_eq_lem_4730 : ∀ e, A.ConvexMeasureNs108 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.IsFinrankNatDegLePred base (src e) ((S e.1).w e.2) ∨
    A.IsCoreArithmeticExistsPred140 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), IsPolynomialRingsIffPred48 ((S e'.1).w e'.2 g) = -IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      matrixLinearDef_900 ((S e'.1).w e'.2 g) = matrixLinearDef_900 ((S e.1).w e.2 g) - len * IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  coreArithmeticDef_2112 : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ TensorRestricts (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = coreArithmeticDef_2112 e.1 b)
  IsCardSumLePred6 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, ArtinGaloisNs846 (A.c i) a → (∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.IsCoreArithmeticExistsPred140 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def IsCoreArithmeticEqPred2424 : Prop := Over fun _ _ _ _ _ D => ∀ l (A : MatrixLinearNs52 l D), IsDerivNormExistsPred D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (CoreArithmeticCatNs A base T)
def IsNormExistsPred92 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, IsNormNeZeroPred12 p l → FinPlaceStruct8 D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : MatrixLinearNs52 l D, A.ConvexMeasureNs1206
def IsNormExistsPred86 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, IsNormNeZeroPred12 p l → FinPlaceStruct8 D α x y → 1 < ‖α‖ →
  ∃ A : MatrixLinearNs52 l D, A.ConvexMeasureNs1206
def IsCoreArithmeticEqPred90 : Prop := WittSubspaceNs1084 → ConvexMeasureStruct48 → IsLogSuppCoeffExistsPred → IsArtinGaloisNePred4 → IsNormExistsPred92
def IsCoreArithmeticEqPred2200 : Prop := WittSubspaceNs1084 → ConvexMeasureStruct48 → IsLogSuppCoeffExistsPred → IsArtinGaloisNePred4 → IsNormExistsPred86
def IsMatrixLinearEqPred1468 : Prop := IsCoreArithmeticEqPred2424 → TensorLiouvilleNs4

theorem core_arithmetic_eq_lem_17648 (h : IsCoreArithmeticEqPred90) : IsArtinGaloisEqPred1994 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem core_arithmetic_eq_lem_3094 (h : IsCoreArithmeticEqPred2200) : IsMatrixLinearEqPred1498 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end Arithmetic2.ArtinGaloisNs304
