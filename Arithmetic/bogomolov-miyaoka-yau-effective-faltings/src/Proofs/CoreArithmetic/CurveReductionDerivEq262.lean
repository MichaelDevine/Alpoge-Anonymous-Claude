module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2982

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] {red : A →+* K}

omit [Algebra k K] in
theorem CoreArithmeticNs2982.deriv_eq_lem_262 {D : A → K} (hD : CoreArithmeticNs2982 p k red D) {x : A} (hx : D x = 0) (y : A)
    (Q : (WittSubspaceCarryNs p k)[X][Y]) : D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_step_hyp_57132 : ∀ u v, D (u + v) = D u + D v := hD.map_add
  have h_step_hyp_5568 : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u := hD.map_mul
  have matrix_linear_le_lem_250 : ∀ a b : K, (a + b) ^ p = a ^ p + b ^ p := fun a b => add_pow_char (x := a) (y := b) (p := p)
  have hC : ∀ a : (WittSubspaceCarryNs p k)[X], D (aeval x a) = 0 := by
    intro a
    induction a using Polynomial.induction_on with
    | C l => rw [aeval_C]; exact hD.map_algebraMap l
    | add f g hf hg => rw [_root_.map_add, h_step_hyp_57132, hf, hg, add_zero]
    | monomial n l ih =>
      rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X, h_step_hyp_5568, hx, ih, mul_zero, mul_zero, add_zero]
  have hmul : ∀ Q R : (WittSubspaceCarryNs p k)[X][Y],
      D (aevalAeval x y Q) = red (aevalAeval x y (derivative Q)) ^ p * D y →
      D (aevalAeval x y R) = red (aevalAeval x y (derivative R)) ^ p * D y →
      D (aevalAeval x y (Q * R)) = red (aevalAeval x y (derivative (Q * R))) ^ p * D y := by
    intro Q R hQ hR
    rw [_root_.map_mul, h_step_hyp_5568, hQ, hR, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul,
      _root_.map_add, matrix_linear_le_lem_250, _root_.map_mul, _root_.map_mul,
      mul_pow, mul_pow]
    ring
  induction Q using Polynomial.induction_on with
  | C a =>
    rw [aevalAeval_C, hC, derivative_C, map_zero, map_zero, zero_pow hp, zero_mul]
  | add f g hf hg =>
    rw [_root_.map_add, h_step_hyp_57132, hf, hg, derivative_add, _root_.map_add, _root_.map_add, matrix_linear_le_lem_250, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    refine hmul _ _ ih ?_
    rw [derivative_X, map_one, map_one, one_pow, one_mul, aevalAeval_Y]

omit [Algebra k K] in
theorem CoreArithmeticNs2982.core_arithmetic_eq_zero_of_deriv_lem {D : A → K} (hD : CoreArithmeticNs2982 p k red D) {x y : A} (hx : D x = 0)
    {G : (WittSubspaceCarryNs p k)[X][Y]} (hG : aevalAeval x y G = 0) (hG' : red (aevalAeval x y (derivative G)) ≠ 0)
    (hgen : ∀ u : A, ∃ Q Q' : (WittSubspaceCarryNs p k)[X][Y], red (aevalAeval x y Q') ≠ 0 ∧
      u * aevalAeval x y Q' = aevalAeval x y Q) (u : A) : D u = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hy : D y = 0 := by
    have h := hD.deriv_eq_lem_262 hx y G
    rw [hG] at h
    have h0 : D 0 = 0 := by
      have h2 := hD.map_add 0 0
      rw [add_zero] at h2
      exact left_eq_add.mp h2
    rw [h0, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero p hG')
  obtain ⟨Q, Q', hQ', h_step_hyp_36160⟩ := hgen u
  have h := hD.map_mul u (aevalAeval x y Q')
  rw [h_step_hyp_36160, hD.deriv_eq_lem_262 hx y Q, hD.deriv_eq_lem_262 hx y Q', hy] at h
  simp only [mul_zero, zero_add] at h
  rw [eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero p hQ')

end Arithmetic2.CurveReduction
