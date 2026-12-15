import Mathlib

noncomputable section
namespace Arithmetic2.CoreArithmeticNs2070
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def matrixLinearDef_900 (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def IsPolynomialRingsIffPred48 (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure ConvexMeasureNs14 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure CoreArithmeticNs212 (D : Derivation K F F) where
  polynomial_rings_lt_lem_158 : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : polynomial_rings_lt_lem_158 p < 1
  prop_fld_810 : ∀ g, IsPolynomialRingsIffPred48 (polynomial_rings_lt_lem_158 g) = 0
  size : ∀ d g, matrixLinearDef_900 (w d g) = matrixLinearDef_900 (polynomial_rings_lt_lem_158 g)
  const : ∀ d (c : K), IsPolynomialRingsIffPred48 (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, polynomial_rings_lt_lem_158 g = polynomial_rings_lt_lem_158 (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | IsPolynomialRingsIffPred48 (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, IsPolynomialRingsIffPred48 (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, polynomial_rings_lt_lem_158 (g - algebraMap K F c) < 1
  matrix_linear_eq_lem_1908 : ConvexMeasureNs14 p polynomial_rings_lt_lem_158 δ0
  ap : ∀ d, ConvexMeasureNs14 p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, polynomial_rings_lt_lem_158 (δ d g - δ0 g - φ * D g) ≤ polynomial_rings_lt_lem_158 p * polynomial_rings_lt_lem_158 g

variable {p K F} {D : Derivation K F F}

def CoreArithmeticNs212.WittSubspaceNs60 (S : CoreArithmeticNs212 p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.polynomial_rings_lt_lem_158 (Polynomial.aeval s P) =
      P.support.sup fun n => S.polynomial_rings_lt_lem_158 (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.polynomial_rings_lt_lem_158 (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.polynomial_rings_lt_lem_158 g

def CoreArithmeticNs212.WittSubspaceNs64 (S : CoreArithmeticNs212 p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)

def CoreArithmeticNs212.PolynomialRingsNs84 (S : CoreArithmeticNs212 p K F D) (sum_eq_lem_2612 : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, matrixLinearDef_900 (u g) = 0) ∧ (∀ c : K, IsPolynomialRingsIffPred48 (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (u g) → n ≤ IsPolynomialRingsIffPred48 (u (D g))) ∧ n - 1 ≤ IsPolynomialRingsIffPred48 (u (D g)) - IsPolynomialRingsIffPred48 (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ sum_eq_lem_2612, IsPolynomialRingsIffPred48 (S.w d g) = IsPolynomialRingsIffPred48 (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (sum_eq_lem_2612 : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → CoreArithmeticNs212 p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).WittSubspaceNs64 base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).PolynomialRingsNs84 (sum_eq_lem_2612 ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ sum_eq_lem_2612 ((S e.1).δ e.2), IsPolynomialRingsIffPred48 ((S e'.1).w e'.2 g) = -IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      matrixLinearDef_900 ((S e'.1).w e'.2 g) = matrixLinearDef_900 ((S e.1).w e.2 g) - len * IsPolynomialRingsIffPred48 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.IsIdealFinrankExistsPred {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F} (C : Complex p K F D base sum_eq_lem_2612)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  nat_deg_ne_zero_of_coeff_lem : ∀ x, (C.S x).WittSubspaceNs60
  top : (C.S C.root).PolynomialRingsNs84 (sum_eq_lem_2612 ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  h_step_hyp_41684 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ IsPolynomialRingsIffPred48 ((C.S x).w d g))

def IsPolynomialRingsLePred30 (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def IsPrimeNormExistsPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def CoreArithmeticNs12 : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (sum_eq_lem_2612 : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (sum_eq_lem_2612 δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base sum_eq_lem_2612,
      Nonempty (C.IsIdealFinrankExistsPred (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def CoreArithmeticNs1992 : Prop := IsPrimeNormExistsPred4 → CoreArithmeticNs12

def IsPrimeSumEqZeroPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → ConvexMeasureNs14 p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def IsPrimeLePred70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → ConvexMeasureNs14 p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def IsMatrixLinearExistsPred324 : Prop := IsPrimeSumEqZeroPred ∧ IsPrimeLePred70

end Arithmetic2.CoreArithmeticNs2070
