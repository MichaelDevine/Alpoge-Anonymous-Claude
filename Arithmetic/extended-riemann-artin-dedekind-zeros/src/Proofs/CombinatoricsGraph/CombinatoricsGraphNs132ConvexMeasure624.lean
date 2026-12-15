module
public import Proofs.CoreArithmetic.CoreArithmeticNs2826CoreArithmeticLt
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.CombinatoricsGraphNs132

def convexMeasureDef_624 (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem coeff_eq_lem_440 (p q : ℝ[X]) (i j : ℕ) : ((convexMeasureDef_624 p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [convexMeasureDef_624, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem poly_eq_lem_232 (p p' q q' : ℝ[X]) : convexMeasureDef_624 (p * p') (q * q') = convexMeasureDef_624 p q * convexMeasureDef_624 p' q' := by
  simp only [convexMeasureDef_624, Polynomial.map_mul, map_mul]
  ring

theorem sum_prod_eq_lem_6 (p q : ℝ[X]) (n : ℕ) : convexMeasureDef_624 (p ^ n) (q ^ n) = convexMeasureDef_624 p q ^ n := by
  simp only [convexMeasureDef_624, Polynomial.map_pow, map_pow]
  ring

theorem poly_eq_lem_20 (a b : ℝ) : convexMeasureDef_624 (C a) (C b) = C (C (a * b)) := by
  simp only [convexMeasureDef_624, map_C, map_mul]
  ring

def polynomial_rings_eq_of_mvpoly_poly_lem_288 (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem combinatorics_graph_eq_lem_6224 (σ τ : ℝ) (p q : ℝ[X]) : polynomial_rings_eq_of_mvpoly_poly_lem_288 σ τ (convexMeasureDef_624 p q) = p.eval σ * q.eval τ := by
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288, convexMeasureDef_624, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem combinatorics_graph_eq_lem_844 (σ τ a : ℝ) : polynomial_rings_eq_of_mvpoly_poly_lem_288 σ τ (C (C a)) = a := by
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]

theorem poly_eq_lem_24 (σ τ : ℝ) : polynomial_rings_eq_of_mvpoly_poly_lem_288 σ τ polyMatrixDef_2 = ArtinGaloisNs1484 σ τ := by
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_288, polyMatrixDef_2, ArtinGaloisNs1484]
  ring

theorem mvpoly_poly_coeff_eq_lem_76 {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, polynomial_rings_eq_of_mvpoly_poly_lem_288 σ τ P = polynomial_rings_eq_of_mvpoly_poly_lem_288 σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem sum_eq_lem_616 (v : Fin 3) : polyMatrixDef_2 = convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v) + convexMeasureDef_624 (core_arithmetic_eq_lem_18 v) (core_arithmetic_eq_lem_18 v) :=
  mvpoly_poly_coeff_eq_lem_76 fun σ τ => by
    rw [map_add, combinatorics_graph_eq_lem_6224, combinatorics_graph_eq_lem_6224, poly_eq_lem_24]
    exact CoreArithmeticNs2826.matrix_linear_eq_lem_1974 v σ τ

theorem sum_eq_lem_2058 : ∑ v, C (C (polynomial_rings_exists_lem_10 v)) * convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v) = polyMatrixDef_2 :=
  mvpoly_poly_coeff_eq_lem_76 fun σ τ => by
    rw [map_sum, poly_eq_lem_24]
    simp only [map_mul, combinatorics_graph_eq_lem_844, combinatorics_graph_eq_lem_6224]
    exact CoreArithmeticNs2826.sum_eq_lem_1264 σ τ

def suppSumDef (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * submoduleDef_8 v ^ (r - l) * core_arithmetic_eq_lem_18 v ^ l

theorem poly_coeff_eq_lem_4 (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : MatrixLinearNs298 r v k l = (suppSumDef r v l).coeff k := rfl

theorem poly_eq_lem_224 (r : ℕ) (v : Fin 3) (l : ℕ) :
    convexMeasureDef_624 (suppSumDef r v l) (suppSumDef r v l) =
      (r.choose l : Polynomial ℝ[X]) * convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v) ^ (r - l) * convexMeasureDef_624 (core_arithmetic_eq_lem_18 v) (core_arithmetic_eq_lem_18 v) ^ l := by
  rw [suppSumDef, poly_eq_lem_232, poly_eq_lem_232, poly_eq_lem_20, sum_prod_eq_lem_6, sum_prod_eq_lem_6, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem sum_mem_lem_764 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem sum_mem_lem_990 {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← sum_mem_lem_764 x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem sum_mem_lem_252 (r : ℕ) (v : Fin 3) :
    polyMatrixDef_2 ^ r = ∑ l ∈ range (r + 1), convexMeasureDef_624 (suppSumDef r v l) (suppSumDef r v l) := by
  rw [sum_eq_lem_616 v, ← sum_mem_lem_764]
  exact sum_congr rfl fun l _ => (poly_eq_lem_224 r v l).symm

theorem coeff_sum_mem_lem_74 (r : ℕ) (v : Fin 3) : MatrixLinearNs298 r v * (MatrixLinearNs298 r v)ᵀ = absDef_208 r := by
  ext i j
  show ∑ l, MatrixLinearNs298 r v i l * MatrixLinearNs298 r v j l = ((polyMatrixDef_2 ^ r).coeff j).coeff i
  rw [sum_mem_lem_252 r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [coeff_eq_lem_440, poly_coeff_eq_lem_4]

theorem sum_mem_lem_540 (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * convexMeasureDef_624 (suppSumDef r v l) (suppSumDef r v l) =
      C (C (r : ℝ)) * convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v) * polyMatrixDef_2 ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [sum_eq_lem_616 v, ← sum_mem_lem_990]
  exact sum_congr rfl fun l _ => by rw [poly_eq_lem_224]

theorem sum_mem_lem_640 (r : ℕ) :
    ∑ v, C (C (polynomial_rings_exists_lem_10 v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * convexMeasureDef_624 (suppSumDef r v l) (suppSumDef r v l) =
      C (C (r : ℝ)) * polyMatrixDef_2 ^ r := by
  simp only [sum_mem_lem_540]
  have e : ∀ v, C (C (polynomial_rings_exists_lem_10 v)) * (C (C (r : ℝ)) * convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v) * polyMatrixDef_2 ^ (r - 1)) =
      (C (C (r : ℝ)) * polyMatrixDef_2 ^ (r - 1)) * (C (C (polynomial_rings_exists_lem_10 v)) * convexMeasureDef_624 (submoduleDef_8 v) (submoduleDef_8 v)) := fun v => by ring
  simp only [e, ← mul_sum, sum_eq_lem_2058]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem matrix_sum_eq_lem_30 (r : ℕ) :
    ∑ v, polynomial_rings_exists_lem_10 v • (MatrixLinearNs298 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (MatrixLinearNs298 r v)ᵀ) = (r : ℝ) • absDef_208 r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (sum_mem_lem_640 r)
  simp only [finset_sum_coeff, coeff_C_mul, coeff_eq_lem_440, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [poly_coeff_eq_lem_4]
  ring

end ArtinDedekindLSeries.Filter.CombinatoricsGraphNs132
