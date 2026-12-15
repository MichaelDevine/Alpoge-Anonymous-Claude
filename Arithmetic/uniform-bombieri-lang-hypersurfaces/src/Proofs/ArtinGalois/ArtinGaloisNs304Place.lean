import Proofs.CoreArithmetic.CoreArithmeticNs2070MatrixLinear900

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Classical Arithmetic2.CoreArithmeticNs2070 Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def Place (u : Valuation F Γ) : Prop := (∀ g, matrixLinearDef_900 (u g) = 0) ∧ ∀ c : K, IsPolynomialRingsIffPred48 (u (algebraMap K F c)) = 0

variable {K}
structure IsDerivNormExistsPred (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, Place K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, Place K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def CoreArithmeticNs2162 (p : ℕ) (K : Type) [Field K] [Algebra K F] (sum_eq_lem_2612 : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ sum_eq_lem_2612, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def TensorRestricts (S : CoreArithmeticNs212 p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.polynomial_rings_lt_lem_158 (IsPolynomialRingsIffPred48 (S.w d g) * algebraMap K F c) ≤ S.polynomial_rings_lt_lem_158 (D g / g) ∧
  ∀ κ : K, S.polynomial_rings_lt_lem_158 (D g / g - algebraMap K F κ) < S.polynomial_rings_lt_lem_158 (algebraMap K F κ) →
    S.polynomial_rings_lt_lem_158 (IsPolynomialRingsIffPred48 (S.w d g) * algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F κ)

structure Core {base : Set F} {sum_eq_lem_2612 : (F → F) → Set F} (C : Complex p K F D base sum_eq_lem_2612) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  coreArithmeticDef_2112 : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ TensorRestricts (C.S e.1) e.2 ∧ ∃ b, e.2 = coreArithmeticDef_2112 e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, Place K u → (∃ g ∈ base, IsPolynomialRingsIffPred48 (u g) ≠ 0) →
    ∃ x d, CoreArithmeticNs2162 p K (sum_eq_lem_2612 ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure FinPlaceStruct8 (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def IsNormNeZeroPred12 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def ArtinGaloisNs846 (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def ConvexMeasureNs1540 (c a ρ : K) : Prop := (ArtinGaloisNs846 c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure CoreArithmeticNs228 (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, IsPolynomialRingsIffPred48 (v a ρ g) = 0
  norm : ∀ a ρ (t : K), matrixLinearDef_900 (v a ρ (ι t)) = Real.log ‖t‖
  matrix_linear_dvd_of_ideal_prime_lem : ∀ a ρ, ConvexMeasureNs1540 c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  statement_type_bridge : ∀ a ρ b σ, ConvexMeasureNs1540 c a ρ → ConvexMeasureNs1540 c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, ArtinGaloisNs846 c a → Place K (u a) ∧ IsPolynomialRingsIffPred48 (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, ConvexMeasureNs1540 c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, ArtinGaloisNs846 c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, ConvexMeasureNs1540 c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  IsSumZmodLePred8 : ∀ a ρ, ConvexMeasureNs1540 c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure ComplexAnalyticNs64 (D : Derivation K F F) (z : F) (c : K) extends CoreArithmeticNs228 D z c where
  δ : K → F → F
  ap : ∀ a ρ, ConvexMeasureNs1540 c a ρ → ConvexMeasureNs14 p (v a ρ) (δ a)
  IsAbelianHeightsLePred24 : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, ConvexMeasureNs1540 c a ρ → ConvexMeasureNs1540 c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  matrix_linear_mem_lem_64 : ∀ a b g, ArtinGaloisNs846 c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, ArtinGaloisNs846 c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def ComplexAnalyticNs64.Germ {D : Derivation K F F} {z : F} {c : K} (H : ComplexAnalyticNs64 l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, ConvexMeasureNs1540 c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      matrixLinearDef_900 (H.v 0 ρ g) = matrixLinearDef_900 (w g) + IsPolynomialRingsIffPred48 (w g) * Real.log ‖if b then ρ else c / ρ‖

def ComplexAnalyticNs64.IsArtinGaloisExistsPred454 {D : Derivation K F F} {z : F} {c : K} (H : ComplexAnalyticNs64 l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure MatrixLinearNs52 (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → CoreArithmeticNs212 p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, ComplexAnalyticNs64 l D (z i) (c i)
  core_arithmetic_eq_lem_4396 : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective core_arithmetic_eq_lem_4396
  combinatorics_graph_eq_lem_462 : ∀ i b, (b = false → c i ≠ 0) → ∃ e, core_arithmetic_eq_lem_4396 e = (i, b)
  germ : ∀ e, (H (core_arithmetic_eq_lem_4396 e).1).Germ (core_arithmetic_eq_lem_4396 e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (core_arithmetic_eq_lem_4396 e).1).δ 0
  prop_fld_1790 : ∀ i, (H i).IsArtinGaloisExistsPred454
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (core_arithmetic_eq_lem_4396 ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (core_arithmetic_eq_lem_4396 ⟨y, d⟩).1 = (core_arithmetic_eq_lem_4396 ⟨y', d'⟩).1) root x
  abs_sum_le_of_matrix_det_lem : ∀ g : F, {i | ∃ a, ArtinGaloisNs846 (c i) a ∧ IsPolynomialRingsIffPred48 ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, Place K u → (∃ g, IsPolynomialRingsIffPred48 (u g) ≠ 0) → ∃ i a, ArtinGaloisNs846 (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure ArtinGaloisNs90 (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def core_arithmetic_eq_lem_236 (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure CoreArithmeticNs228.MatrixLinearNs364 {D : Derivation K F F} {z : F} {c : K} (H : CoreArithmeticNs228 D z c) (η : F) : Prop where
  small : ∀ a ρ, ConvexMeasureNs1540 c a ρ → H.v a ρ η < 1
  value : ∀ a, ArtinGaloisNs846 c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), ArtinGaloisNs846 c a → Place K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def MatrixLinearNs1334 (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ core_arithmetic_eq_lem_236 z c η ∧ aeval z P / (g * aeval z Q) ∈ core_arithmetic_eq_lem_236 z c η
def ArtinGaloisNs2378 (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end Arithmetic2.ArtinGaloisNs304
