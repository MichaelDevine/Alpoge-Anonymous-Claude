module
public import Proofs.Polynomial.PolyDetFilterLt
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace aux_sym_10207.Filter.PolyMatrixNs3

def aux_decl_828 (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem coeff_eq_of_poly_lem_28 (p q : ℝ[X]) (i j : ℕ) : ((aux_decl_828 p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [aux_decl_828, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem eq_of_poly_lem_207 (p p' q q' : ℝ[X]) : aux_decl_828 (p * p') (q * q') = aux_decl_828 p q * aux_decl_828 p' q' := by
  simp only [aux_decl_828, Polynomial.map_mul, map_mul]
  ring

theorem aux_eq_lem_348 (p q : ℝ[X]) (n : ℕ) : aux_decl_828 (p ^ n) (q ^ n) = aux_decl_828 p q ^ n := by
  simp only [aux_decl_828, Polynomial.map_pow, map_pow]
  ring

theorem aux_eq_lem_1364 (a b : ℝ) : aux_decl_828 (C a) (C b) = C (C (a * b)) := by
  simp only [aux_decl_828, map_C, map_mul]
  ring

def aux_sym_2598 (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem eval_eq_of_poly_lem_31 (σ τ : ℝ) (p q : ℝ[X]) : aux_sym_2598 σ τ (aux_decl_828 p q) = p.eval σ * q.eval τ := by
  simp only [aux_sym_2598, aux_decl_828, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem aux_eq_lem_2622 (σ τ a : ℝ) : aux_sym_2598 σ τ (C (C a)) = a := by
  simp [aux_sym_2598]

theorem aux_eq_lem_1568 (σ τ : ℝ) : aux_sym_2598 σ τ polyDef_38 = aux_sym_5171 σ τ := by
  simp [aux_sym_2598, polyDef_38, aux_sym_5171]
  ring

theorem aux_lem_10768 {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, aux_sym_2598 σ τ P = aux_sym_2598 σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem aux_eq_lem_4057 (v : Fin 3) : polyDef_38 = aux_decl_828 (aux_decl_227 v) (aux_decl_227 v) + aux_decl_828 (aux_decl_28 v) (aux_decl_28 v) :=
  aux_lem_10768 fun σ τ => by
    rw [map_add, eval_eq_of_poly_lem_31, eval_eq_of_poly_lem_31, aux_eq_lem_1568]
    exact PolyDetNs.eval_eq_lem_18 v σ τ

theorem sum_eq_lem_727 : ∑ v, C (C (aux_decl_274 v)) * aux_decl_828 (aux_decl_227 v) (aux_decl_227 v) = polyDef_38 :=
  aux_lem_10768 fun σ τ => by
    rw [map_sum, aux_eq_lem_1568]
    simp only [map_mul, aux_eq_lem_2622, eval_eq_of_poly_lem_31]
    exact PolyDetNs.eval_sum_eq_lem_9 σ τ

def aux_sym_139 (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * aux_decl_227 v ^ (r - l) * aux_decl_28 v ^ l

theorem coeff_eq_lem_9 (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : aux_sym_998 r v k l = (aux_sym_139 r v l).coeff k := rfl

theorem poly_lem_114 (r : ℕ) (v : Fin 3) (l : ℕ) :
    aux_decl_828 (aux_sym_139 r v l) (aux_sym_139 r v l) =
      (r.choose l : Polynomial ℝ[X]) * aux_decl_828 (aux_decl_227 v) (aux_decl_227 v) ^ (r - l) * aux_decl_828 (aux_decl_28 v) (aux_decl_28 v) ^ l := by
  rw [aux_sym_139, eq_of_poly_lem_207, eq_of_poly_lem_207, aux_eq_lem_1364, aux_eq_lem_348, aux_eq_lem_348, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem sum_eq_lem_355 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem sum_mem_lem_23 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← sum_eq_lem_355 x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem sum_eq_lem_90 (r : ℕ) (v : Fin 3) :
    polyDef_38 ^ r = ∑ l ∈ range (r + 1), aux_decl_828 (aux_sym_139 r v l) (aux_sym_139 r v l) := by
  rw [aux_eq_lem_4057 v, ← sum_eq_lem_355]
  exact sum_congr rfl fun l _ => (poly_lem_114 r v l).symm

theorem aux_eq_lem_10205 (r : ℕ) (v : Fin 3) : aux_sym_998 r v * (aux_sym_998 r v)ᵀ = auxDef_4613 r := by
  ext i j
  show ∑ l, aux_sym_998 r v i l * aux_sym_998 r v j l = ((polyDef_38 ^ r).coeff j).coeff i
  rw [sum_eq_lem_90 r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [coeff_eq_of_poly_lem_28, coeff_eq_lem_9]

theorem sum_mem_lem_14 (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * aux_decl_828 (aux_sym_139 r v l) (aux_sym_139 r v l) =
      C (C (r : ℝ)) * aux_decl_828 (aux_decl_227 v) (aux_decl_227 v) * polyDef_38 ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [aux_eq_lem_4057 v, ← sum_mem_lem_23]
  exact sum_congr rfl fun l _ => by rw [poly_lem_114]

theorem sum_mem_lem_19 (r : ℕ) :
    ∑ v, C (C (aux_decl_274 v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * aux_decl_828 (aux_sym_139 r v l) (aux_sym_139 r v l) =
      C (C (r : ℝ)) * polyDef_38 ^ r := by
  simp only [sum_mem_lem_14]
  have e : ∀ v, C (C (aux_decl_274 v)) * (C (C (r : ℝ)) * aux_decl_828 (aux_decl_227 v) (aux_decl_227 v) * polyDef_38 ^ (r - 1)) =
      (C (C (r : ℝ)) * polyDef_38 ^ (r - 1)) * (C (C (aux_decl_274 v)) * aux_decl_828 (aux_decl_227 v) (aux_decl_227 v)) := fun v => by ring
  simp only [e, ← mul_sum, sum_eq_lem_727]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem matrix_sum_eq_lem_3 (r : ℕ) :
    ∑ v, aux_decl_274 v • (aux_sym_998 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (aux_sym_998 r v)ᵀ) = (r : ℝ) • auxDef_4613 r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (sum_mem_lem_19 r)
  simp only [finset_sum_coeff, coeff_C_mul, coeff_eq_of_poly_lem_28, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [coeff_eq_lem_9]
  ring

end aux_sym_10207.Filter.PolyMatrixNs3
