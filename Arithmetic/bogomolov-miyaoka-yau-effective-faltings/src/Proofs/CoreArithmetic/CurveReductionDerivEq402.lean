module
public import Proofs.CoreArithmetic.CurveReductionPolynomialRingsEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

private theorem deriv_eq_lem_402 (u v : R[X][Y]) : polynomial_rings_eq_lem_2266 (u + v) = polynomial_rings_eq_lem_2266 u + polynomial_rings_eq_lem_2266 v := by
  simp only [polynomial_rings_eq_lem_2266, map_add]

private theorem poly_deriv_coeff_eq_lem (n : ℕ) (a : R[X]) : polynomial_rings_eq_lem_2266 (monomial n a) = monomial n (derivative a) := by
  rw [polynomial_rings_eq_lem_2266, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem poly_deriv_coeff_lt_lem (u : R[X][Y]) (j : ℕ) : (polynomial_rings_eq_lem_2266 u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [deriv_eq_lem_402, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [poly_deriv_coeff_eq_lem, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem core_arithmetic_eq_lem_16618 (u v : R[X][Y]) : polynomial_rings_eq_lem_2266 (u + v) = polynomial_rings_eq_lem_2266 u + polynomial_rings_eq_lem_2266 v :=
  deriv_eq_lem_402 u v

theorem core_arithmetic_eq_lem_22768 (u v : R[X][Y]) : polynomial_rings_eq_lem_2266 (u - v) = polynomial_rings_eq_lem_2266 u - polynomial_rings_eq_lem_2266 v := by
  ext1 j; simp [poly_deriv_coeff_lt_lem]

theorem deriv_eq_lem_802 (u v : R[X][Y]) : polynomial_rings_eq_lem_2266 (u * v) = polynomial_rings_eq_lem_2266 u * v + u * polynomial_rings_eq_lem_2266 v := by
  simp only [polynomial_rings_eq_lem_2266, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem deriv_coeff_eq_zero_lem_16 (q : R[X]) : polynomial_rings_eq_lem_2266 (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [poly_deriv_coeff_lt_lem, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeff_eq_zero_lem_248 : polynomial_rings_eq_lem_2266 (Y : R[X][Y]) = 0 := by
  ext1 j; rw [poly_deriv_coeff_lt_lem, coeff_X, coeff_zero]; split_ifs <;> simp

theorem core_arithmetic_eq_lem_24852 (f : R →+* S) (u : R[X][Y]) :
    polynomial_rings_eq_lem_2266 (u.map (mapRingHom f)) = (polynomial_rings_eq_lem_2266 u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, poly_deriv_coeff_lt_lem, poly_deriv_coeff_lt_lem, coeff_map]
  exact derivative_map _ _

theorem deriv_eq_lem_32 (G u v : R[X][Y]) : polynomial_rings_eq_lem_660 G (u + v) = polynomial_rings_eq_lem_660 G u + polynomial_rings_eq_lem_660 G v := by
  simp only [polynomial_rings_eq_lem_660, core_arithmetic_eq_lem_16618, derivative_add]; ring

theorem deriv_eq_lem_226 (G u v : R[X][Y]) : polynomial_rings_eq_lem_660 G (u - v) = polynomial_rings_eq_lem_660 G u - polynomial_rings_eq_lem_660 G v := by
  simp only [polynomial_rings_eq_lem_660, core_arithmetic_eq_lem_22768, derivative_sub]; ring

theorem deriv_eq_zero_lem_60 (G u v : R[X][Y]) : polynomial_rings_eq_lem_660 G (u * v) = polynomial_rings_eq_lem_660 G u * v + u * polynomial_rings_eq_lem_660 G v := by
  simp only [polynomial_rings_eq_lem_660, deriv_eq_lem_802, derivative_mul]; ring

theorem deriv_eq_zero_lem_38 (G : R[X][Y]) : polynomial_rings_eq_lem_660 G G = 0 := by
  simp only [polynomial_rings_eq_lem_660]; ring

theorem deriv_eq_lem_136 (G : R[X][Y]) (q : R[X]) : polynomial_rings_eq_lem_660 G (C q) = derivative G * C (derivative q) := by
  simp [polynomial_rings_eq_lem_660, deriv_coeff_eq_zero_lem_16]

theorem core_arithmetic_eq_lem_22484 (f : R →+* S) (G u : R[X][Y]) :
    polynomial_rings_eq_lem_660 (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (polynomial_rings_eq_lem_660 G u).map (mapRingHom f) := by
  simp only [polynomial_rings_eq_lem_660, Polynomial.map_sub, Polynomial.map_mul, derivative_map, core_arithmetic_eq_lem_24852]

theorem core_arithmetic_eq_lem_5680 (f : R →+* S) (G d a : R[X][Y]) :
    polynomial_rings_eq_lem_1032 (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (polynomial_rings_eq_lem_1032 G d a).map (mapRingHom f) := by
  simp only [polynomial_rings_eq_lem_1032, core_arithmetic_eq_lem_22484, Polynomial.map_sub, Polynomial.map_mul]

private theorem core_arithmetic_eq_lem_10668 (c : R) (u : R[X][Y]) : polynomial_rings_eq_lem_2266 (c • u) = c • polynomial_rings_eq_lem_2266 u := by
  ext1 j; simp [poly_deriv_coeff_lt_lem]

private theorem core_arithmetic_eq_lem_20958 (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    polynomial_rings_eq_lem_660 G (c • u) = c • polynomial_rings_eq_lem_660 G u := by
  simp only [polynomial_rings_eq_lem_660, core_arithmetic_eq_lem_10668, derivative_smul, smul_sub, mul_smul_comm]

private theorem sum_mem_lem_924 {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    polynomial_rings_eq_lem_660 G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • polynomial_rings_eq_lem_660 G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_rings_eq_lem_660, polynomial_rings_eq_lem_2266, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_eq_lem_32, core_arithmetic_eq_lem_20958, ih]

theorem sum_mem_lem_1856 {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    polynomial_rings_eq_lem_1032 G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • polynomial_rings_eq_lem_1032 G d (v a) := by
  rw [polynomial_rings_eq_lem_1032, sum_mem_lem_924, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [polynomial_rings_eq_lem_1032, smul_sub, mul_smul_comm, smul_mul_assoc]

private def Chain2 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (polynomial_rings_eq_lem_2266 u) * d x + aevalAeval x y (derivative u) * d y

theorem deriv_eq_lem_266 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (polynomial_rings_eq_lem_2266 u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], Chain2 d x y p → Chain2 d x y q → Chain2 d x y (p * q) := by
    intro p q hp hq
    simp only [Chain2] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, deriv_eq_lem_802, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have matrix_linear_le_lem_250 : ∀ p q : R[X][Y], Chain2 d x y p → Chain2 d x y q → Chain2 d x y (p + q) := by
    intro p q hp hq
    simp only [Chain2] at hp hq ⊢
    rw [map_add, map_add, hp, hq, core_arithmetic_eq_lem_16618, derivative_add]
    simp only [map_add]
    ring
  have h_step_hyp_31332 : ∀ r : R, Chain2 d x y (C (C r)) := by
    intro r
    simp [Chain2, deriv_coeff_eq_zero_lem_16]
  have hX : Chain2 d x y (C X) := by
    simp [Chain2, deriv_coeff_eq_zero_lem_16]
  have hY : Chain2 d x y Y := by
    simp [Chain2, coeff_eq_zero_lem_248]
  have hC : ∀ a : R[X], Chain2 d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact h_step_hyp_31332 r
    | add p q hp hq => rw [C_add]; exact matrix_linear_le_lem_250 _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : Chain2 d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact matrix_linear_le_lem_250 _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem deriv_eq_lem_636 [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (polynomial_rings_eq_lem_660 G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := deriv_eq_lem_266 d x y u
  have h := deriv_eq_lem_266 d x y G
  rw [hG, map_zero] at h
  simp only [polynomial_rings_eq_lem_660, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end Arithmetic2.CurveReduction
