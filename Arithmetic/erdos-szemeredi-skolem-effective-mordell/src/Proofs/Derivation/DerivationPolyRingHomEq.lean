module
public import Proofs.Polynomial.PolyCoeffSum

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S]

private theorem eq_of_poly_lem_127 (u v : R[X][Y]) : aux_decl_624 (u + v) = aux_decl_624 u + aux_decl_624 v := by
  simp only [aux_decl_624, map_add]

private theorem eq_of_poly_lem_12 (n : ℕ) (a : R[X]) : aux_decl_624 (monomial n a) = monomial n (derivative a) := by
  rw [aux_decl_624, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem coeff_eq_of_poly_lem_42 (u : R[X][Y]) (j : ℕ) : (aux_decl_624 u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [eq_of_poly_lem_127, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [eq_of_poly_lem_12, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem eq_of_poly_lem_190 (u v : R[X][Y]) : aux_decl_624 (u + v) = aux_decl_624 u + aux_decl_624 v :=
  eq_of_poly_lem_127 u v

theorem eq_of_poly_lem_267 (u v : R[X][Y]) : aux_decl_624 (u - v) = aux_decl_624 u - aux_decl_624 v := by
  ext1 j; simp [coeff_eq_of_poly_lem_42]

theorem eq_of_poly_lem_275 (u v : R[X][Y]) : aux_decl_624 (u * v) = aux_decl_624 u * v + u * aux_decl_624 v := by
  simp only [aux_decl_624, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem poly_eq_lem_127 (q : R[X]) : aux_decl_624 (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [coeff_eq_of_poly_lem_42, coeff_C, coeff_C]; split_ifs <;> simp

theorem poly_eq_zero_lem_20 : aux_decl_624 (Y : R[X][Y]) = 0 := by
  ext1 j; rw [coeff_eq_of_poly_lem_42, coeff_X, coeff_zero]; split_ifs <;> simp

theorem eq_of_poly_ring_hom_lem_60 (f : R →+* S) (u : R[X][Y]) :
    aux_decl_624 (u.map (mapRingHom f)) = (aux_decl_624 u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, coeff_eq_of_poly_lem_42, coeff_eq_of_poly_lem_42, coeff_map]
  exact derivative_map _ _

theorem eq_of_poly_lem_8 (G u v : R[X][Y]) : aux_decl_499 G (u + v) = aux_decl_499 G u + aux_decl_499 G v := by
  simp only [aux_decl_499, eq_of_poly_lem_190, derivative_add]; ring

theorem eq_of_poly_lem_57 (G u v : R[X][Y]) : aux_decl_499 G (u - v) = aux_decl_499 G u - aux_decl_499 G v := by
  simp only [aux_decl_499, eq_of_poly_lem_267, derivative_sub]; ring

theorem eq_of_poly_lem_116 (G u v : R[X][Y]) : aux_decl_499 G (u * v) = aux_decl_499 G u * v + u * aux_decl_499 G v := by
  simp only [aux_decl_499, eq_of_poly_lem_275, derivative_mul]; ring

theorem eq_zero_of_poly_lem_12 (G : R[X][Y]) : aux_decl_499 G G = 0 := by
  simp only [aux_decl_499]; ring

theorem eq_of_poly_lem_30 (G : R[X][Y]) (q : R[X]) : aux_decl_499 G (C q) = derivative G * C (derivative q) := by
  simp [aux_decl_499, poly_eq_lem_127]

theorem eq_of_poly_ring_hom_lem_55 (f : R →+* S) (G u : R[X][Y]) :
    aux_decl_499 (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (aux_decl_499 G u).map (mapRingHom f) := by
  simp only [aux_decl_499, Polynomial.map_sub, Polynomial.map_mul, derivative_map, eq_of_poly_ring_hom_lem_60]

theorem of_poly_ring_hom_lem_12 (f : R →+* S) (G d a : R[X][Y]) :
    aux_decl_533 (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (aux_decl_533 G d a).map (mapRingHom f) := by
  simp only [aux_decl_533, eq_of_poly_ring_hom_lem_55, Polynomial.map_sub, Polynomial.map_mul]

private theorem eq_of_poly_lem_117 (c : R) (u : R[X][Y]) : aux_decl_624 (c • u) = c • aux_decl_624 u := by
  ext1 j; simp [coeff_eq_of_poly_lem_42]

private theorem eq_of_poly_lem_248 (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    aux_decl_499 G (c • u) = c • aux_decl_499 G u := by
  simp only [aux_decl_499, eq_of_poly_lem_117, derivative_smul, smul_sub, mul_smul_comm]

private theorem sum_eq_of_poly_finset_lem_11 {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    aux_decl_499 G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • aux_decl_499 G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_decl_499, aux_decl_624, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_poly_lem_8, eq_of_poly_lem_248, ih]

theorem sum_eq_of_poly_finset_lem_15 {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    aux_decl_533 G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • aux_decl_533 G d (v a) := by
  rw [aux_decl_533, sum_eq_of_poly_finset_lem_11, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [aux_decl_533, smul_sub, mul_smul_comm, smul_mul_assoc]

private def AuxNs423 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (aux_decl_624 u) * d x + aevalAeval x y (derivative u) * d y

theorem eq_of_derivation_poly_lem_4 [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (aux_decl_624 u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], AuxNs423 d x y p → AuxNs423 d x y q → AuxNs423 d x y (p * q) := by
    intro p q hp hq
    simp only [AuxNs423] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, eq_of_poly_lem_275, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have aux_sym_1264 : ∀ p q : R[X][Y], AuxNs423 d x y p → AuxNs423 d x y q → AuxNs423 d x y (p + q) := by
    intro p q hp hq
    simp only [AuxNs423] at hp hq ⊢
    rw [map_add, map_add, hp, hq, eq_of_poly_lem_190, derivative_add]
    simp only [map_add]
    ring
  have h_step_27643 : ∀ r : R, AuxNs423 d x y (C (C r)) := by
    intro r
    simp [AuxNs423, poly_eq_lem_127]
  have hX : AuxNs423 d x y (C X) := by
    simp [AuxNs423, poly_eq_lem_127]
  have hY : AuxNs423 d x y Y := by
    simp [AuxNs423, poly_eq_zero_lem_20]
  have hC : ∀ a : R[X], AuxNs423 d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact h_step_27643 r
    | add p q hp hq => rw [C_add]; exact aux_sym_1264 _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : AuxNs423 d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact aux_sym_1264 _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem eq_of_derivation_poly_lem_8 [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (aux_decl_499 G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := eq_of_derivation_poly_lem_4 d x y u
  have h := eq_of_derivation_poly_lem_4 d x y G
  rw [hG, map_zero] at h
  simp only [aux_decl_499, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end aux_sym_5167.aux_sym_3096
