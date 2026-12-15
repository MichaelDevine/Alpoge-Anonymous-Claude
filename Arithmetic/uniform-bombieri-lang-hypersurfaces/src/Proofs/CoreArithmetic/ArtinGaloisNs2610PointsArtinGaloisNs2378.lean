import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace Arithmetic2.ArtinGaloisNs2610

structure ArtinGaloisNs2378 {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  IrredStruct2 : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def artin_galois_exists_lem_16 (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def matrixLinearDef_4 (z : L) : ℝ := ⨅ p, v (z - B p)
def ConvexMeasurePermNs (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (artin_galois_exists_lem_16 B r z) * matrixLinearDef_4 v B z ^ 2 ≤ κ
def IsCoreArithmeticLePred310 (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def matrixDetDerivDef_4 {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure MatrixLinearNs1942 (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace MatrixLinearNs1942
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : MatrixLinearNs1942 L e n)

def deriv_sum_eq_of_coeff_lem (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def sumDef_10 : L := ∏ a, Z.deriv_sum_eq_of_coeff_lem a
def Tangent2 (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.deriv_sum_eq_of_coeff_lem a * β a
def sumDef_294 (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def IsCombinatoricsGraphLtPred14 (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def mvpolyPolyDef_6 (p : ZMod n × Finset (ZMod n)) : L := Z.sumDef_294 p.2 * ∏ t ∈ IsCombinatoricsGraphLtPred14 p, Z.deriv_sum_eq_of_coeff_lem t
end MatrixLinearNs1942

def polynomialRingsDef_906 (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def IsMatrixLinearExistsPred472 (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ polynomialRingsDef_906 e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def mvpolyPolyIdealDef (e n : ℕ) [NeZero n] : ℕ := #(polynomialRingsDef_906 e n) * (n + 1)

namespace MatrixLinearNs1942
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : MatrixLinearNs1942 L e n) (v : AbsoluteValue L ℝ)

def matrixLinearDef_20 (S : Finset (ZMod n)) : L :=
  (∏ j, Z.mvpolyPolyDef_6 (j, S.image (· + j))) * (1 - Z.sumDef_10⁻¹) ^ (n - (e + 3))
def val_exists_lem (S : Finset (ZMod n)) : L := Z.matrixLinearDef_20 S ^ #(polynomialRingsDef_906 e n) * ∏ p ∈ polynomialRingsDef_906 e n, Z.mvpolyPolyDef_6 p
def polynomial_rings_eq_lem_2 (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def CoreArithmeticNs1634 : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end MatrixLinearNs1942

structure CoreArithmeticPointsNs (L : Type) [Field L] (e n : ℕ) extends MatrixLinearNs1942 L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  IsMatrixLePred24 : Injective (Sum.elim x fun j => f.eval (c j))

namespace CoreArithmeticPointsNs
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : CoreArithmeticPointsNs L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.deriv_sum_eq_of_coeff_lem (a - 1))
  fun j => artin_galois_exists_lem_16 Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def zmodZmodDef_236 (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def IsProdLtPred2 : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def sum_ne_zero_of_abs_lem (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def IsCoeffLtPred10 (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def convex_measure_prop_lem_12 (z : L) (s : ℝ) : ℝ := s * Z.IsCoeffLtPred10 v z s
def IsAbsLePred28 (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.sum_ne_zero_of_abs_lem v j) / (v Z.sumDef_10 * v Z.IsProdLtPred2)
def wittSubspaceDef_534 (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.IsCoeffLtPred10 v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ MatrixLinearNs1942.IsCombinatoricsGraphLtPred14 p, Z.IsCoeffLtPred10 v (Z.x t) (Z.polynomial_rings_eq_lem_2 v t)
def CoreArithmeticNs236 (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.IsAbsLePred28 v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.IsAbsLePred28 v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ matrixLinearDef_4 v Z.x z = s ∧ v (artin_galois_exists_lem_16 Z.x r z) * s ^ 2 = M
structure MatrixLinearExpansionNs (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : ConvexMeasurePermNs v Z.x r M
  matrix_linear_eq_of_val_lem_14 : ∃ κ, 0 ≤ κ ∧ κ < M ∧ ConvexMeasurePermNs v Z.B (Z.zmodZmodDef_236 r) κ
structure Chain2 (sum_mem_of_ideal_lem_10 : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = sum_mem_of_ideal_lem_10 a
  step : ∀ a, Z.convex_measure_prop_lem_12 v (Z.x a) (sum_mem_of_ideal_lem_10 a) = sum_mem_of_ideal_lem_10 (a + 1)
  matrix_linear_le_lem_170 : ∃ a, 0 < Z.IsAbsLePred28 v (Z.x a) (sum_mem_of_ideal_lem_10 a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  deriv_sum_eq_of_coeff_lem : ∀ a, ∃ z : ℤ, v (Z.deriv_sum_eq_of_coeff_lem a) = q ^ z
  IsCoeffLtPred10 : ∀ a b, a ≠ b → ∃ z : ℤ, Z.IsCoeffLtPred10 v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure Place (q W : ℝ) : Prop where
  core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378 v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  deriv_norm_eventually_lem : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.CoreArithmeticNs1634 v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.sumDef_294 p.2) * ∏ t ∈ MatrixLinearNs1942.IsCombinatoricsGraphLtPred14 p, Z.IsCoeffLtPred10 v (Z.x t) (Z.polynomial_rings_eq_lem_2 v t)
def IsCoreArithmeticIffPred32 (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.deriv_sum_eq_of_coeff_lem a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.sumDef_10 - 1) ≤ q ^ (n / m)
end CoreArithmeticPointsNs

end Arithmetic2.ArtinGaloisNs2610
