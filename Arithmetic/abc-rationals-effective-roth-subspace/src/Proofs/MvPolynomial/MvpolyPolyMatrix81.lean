module

public import Proofs.Measure.MeasurePolyMatrix7

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033.AuxNs1672
variable {A : Type} [CommRing A]

def aux_decl_138 (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem coeff_sum_eq_of_poly_lem_32 {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem lt_of_poly_lem_7 {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem poly_lt_lem_22 {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem eq_of_poly_lem_123 (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    polyMatrixCoeffDef_3 q e e' *ᵥ aux_decl_138 e f = aux_decl_138 e' (q * f) := by
  funext r
  conv_rhs => rw [← coeff_sum_eq_of_poly_lem_32 hf]
  simp only [mulVec, dotProduct, polyMatrixCoeffDef_3, aux_decl_138, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem poly_le_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (polyMatrixDef_9 g i).natDegree ≤ 1 := natDegree_linear_le

theorem poly_le_of_matrix_lem_3 (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (polyMatrixDef_9 g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (poly_le_of_matrix_lem_2 g i)

theorem lt_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := poly_le_of_matrix_lem_3 g 0 j
  have h₁ := poly_le_of_matrix_lem_3 g 1 (e - 1 - j)
  omega

theorem poly_lt_lem_29 {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = aux_decl_138 e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [aux_decl_138, Fin.val_inj]

theorem eq_of_poly_lem_36 {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : aux_decl_138 e f = aux_decl_138 e f') : f = f' := by
  rw [← coeff_sum_eq_of_poly_lem_32 hf, ← coeff_sum_eq_of_poly_lem_32 hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem sum_lem_207 (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem aux_lem_585 (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem eq_of_matrix_lem_769 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (polyMatrixDef_9 g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [sum_lem_207, polyMatrixDef_9, coeff_X, coeff_C]
  ring

theorem eq_of_matrix_lem_947 (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (polyMatrixDef_9 g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [sum_lem_207]
  | succ n ih => rw [pow_succ, aux_lem_585 p (poly_le_of_matrix_lem_3 g i n) (poly_le_of_matrix_lem_2 g i), ih, eq_of_matrix_lem_769, pow_succ]

theorem eq_of_matrix_ring_hom_lem_31 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (polyMatrixDef_9 g i).map φ = polyMatrixDef_9 (g.map φ) i := by
  simp [polyMatrixDef_9]

theorem eq_of_matrix_ring_hom_lem_38 {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (matrixDef_277 g e).map φ = matrixDef_277 (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, matrixDef_277, ← eq_of_matrix_ring_hom_lem_31, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem of_matrix_lem_360 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : aux_sym_8762 p e * matrixDef_277 γ e =
    aux_sym_8762 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := aux_lem_585 p (poly_le_of_matrix_lem_3 γ 0 j) (poly_le_of_matrix_lem_3 γ 1 (d - j))
  rw [eq_of_matrix_lem_947, eq_of_matrix_lem_947, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), sum_lem_207] at h
  exact h

theorem sum_eq_of_matrix_lem_30 (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    matrixDef_277 g e *ᵥ y = aux_decl_138 e (∑ j, C (y j) * (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, matrixDef_277, aux_decl_138, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem eq_of_matrix_lem_269 (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    polyMatrixDef_9 (g * γ) i = C (g i 0) * polyMatrixDef_9 γ 0 + C (g i 1) * polyMatrixDef_9 γ 1 := by
  simp only [polyMatrixDef_9, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem eq_of_matrix_lem_552 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : matrixDef_277 (g * γ) e = matrixDef_277 γ e * matrixDef_277 g e := by
  ext i j
  have h := congrFun₂ (of_matrix_lem_360 (g.map C) (polyMatrixDef_9 γ 0, polyMatrixDef_9 γ 1) e) () j
  simp only [← eq_of_matrix_ring_hom_lem_38, aux_sym_8762, Matrix.mul_apply, Matrix.map_apply, ← eq_of_matrix_lem_269] at h
  rw [matrixDef_277, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem matrix_eq_lem_212 (e : ℕ) : matrixDef_277 (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [matrixDef_277, polyMatrixDef_9, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem det_ne_zero_of_matrix_lem_22 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (matrixDef_277 g e).det ≠ 0 := by
  have h := congrArg det (eq_of_matrix_lem_552 g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, matrix_eq_lem_212, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end aux_sym_4249.aux_sym_10033.AuxNs1672
