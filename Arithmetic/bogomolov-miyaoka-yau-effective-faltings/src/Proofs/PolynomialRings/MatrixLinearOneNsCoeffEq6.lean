module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs
variable {A : Type} [CommRing A]

def coeff_eq_lem_6 (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem coeff_eq_of_deg_sum_lem_10 {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem deg_lt_of_nat_deg_lem_4 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem deg_lt_lem_30 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem polynomial_rings_eq_of_deg_lem_8 (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    matrixCoeffDef_6 q e e' *ᵥ coeff_eq_lem_6 e f = coeff_eq_lem_6 e' (q * f) := by
  funext r
  conv_rhs => rw [← coeff_eq_of_deg_sum_lem_10 hf]
  simp only [mulVec, dotProduct, matrixCoeffDef_6, coeff_eq_lem_6, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem matrix_nat_deg_le_lem_2 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (matrixMatrixDef_274 g i).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_nat_deg_le_lem_4 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (matrixMatrixDef_274 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (matrix_nat_deg_le_lem_2 g i)

theorem deg_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := matrix_nat_deg_le_lem_4 g 0 j
  have h₁ := matrix_nat_deg_le_lem_4 g 1 (e - 1 - j)
  omega

theorem deg_sum_lt_lem_4 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = coeff_eq_lem_6 e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [coeff_eq_lem_6, Fin.val_inj]

theorem polynomial_rings_eq_of_deg_lem_2 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : coeff_eq_lem_6 e f = coeff_eq_lem_6 e f') : f = f' := by
  rw [← coeff_eq_of_deg_sum_lem_10 hf, ← coeff_eq_of_deg_sum_lem_10 hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem coeff_prop_of_sum_lem_16 (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem artin_galois_mem_lem_24 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem polynomial_rings_eq_of_matrix_lem_154 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (matrixMatrixDef_274 g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [coeff_prop_of_sum_lem_16, matrixMatrixDef_274, coeff_X, coeff_C]
  ring

theorem polynomial_rings_eq_of_matrix_lem_194 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (matrixMatrixDef_274 g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [coeff_prop_of_sum_lem_16]
  | succ n ih => rw [pow_succ, artin_galois_mem_lem_24 p (matrix_nat_deg_le_lem_4 g i n) (matrix_nat_deg_le_lem_2 g i), ih, polynomial_rings_eq_of_matrix_lem_154, pow_succ]

theorem polynomial_rings_eq_of_matrix_lem_134 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (matrixMatrixDef_274 g i).map φ = matrixMatrixDef_274 (g.map φ) i := by
  simp [matrixMatrixDef_274]

theorem polynomial_rings_eq_of_matrix_lem_174 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrixDef_736 g e).map φ = matrixDef_736 (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, matrixDef_736, ← polynomial_rings_eq_of_matrix_lem_134, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem polynomial_rings_eq_of_matrix_lem_176 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : matrixDef_770 p e * matrixDef_736 γ e =
    matrixDef_770 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := artin_galois_mem_lem_24 p (matrix_nat_deg_le_lem_4 γ 0 j) (matrix_nat_deg_le_lem_4 γ 1 (d - j))
  rw [polynomial_rings_eq_of_matrix_lem_194, polynomial_rings_eq_of_matrix_lem_194, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), coeff_prop_of_sum_lem_16] at h
  exact h

theorem sum_eq_of_matrix_lem_114 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    matrixDef_736 g e *ᵥ y = coeff_eq_lem_6 e (∑ j, C (y j) * (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, matrixDef_736, coeff_eq_lem_6, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem polynomial_rings_eq_of_matrix_lem_54 (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    matrixMatrixDef_274 (g * γ) i = C (g i 0) * matrixMatrixDef_274 γ 0 + C (g i 1) * matrixMatrixDef_274 γ 1 := by
  simp only [matrixMatrixDef_274, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem polynomial_rings_eq_of_matrix_lem_104 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : matrixDef_736 (g * γ) e = matrixDef_736 γ e * matrixDef_736 g e := by
  ext i j
  have h := congrFun₂ (polynomial_rings_eq_of_matrix_lem_176 (g.map C) (matrixMatrixDef_274 γ 0, matrixMatrixDef_274 γ 1) e) () j
  simp only [← polynomial_rings_eq_of_matrix_lem_174, matrixDef_770, Matrix.mul_apply, Matrix.map_apply, ← polynomial_rings_eq_of_matrix_lem_54] at h
  rw [matrixDef_736, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem matrix_det_coeff_ne_zero_lem (e : ℕ) : matrixDef_736 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [matrixDef_736, matrixMatrixDef_274, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem det_ne_zero_of_matrix_lem_50 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (matrixDef_736 g e).det ≠ 0 := by
  have h := congrArg det (polynomial_rings_eq_of_matrix_lem_104 g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, matrix_det_coeff_ne_zero_lem, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs
