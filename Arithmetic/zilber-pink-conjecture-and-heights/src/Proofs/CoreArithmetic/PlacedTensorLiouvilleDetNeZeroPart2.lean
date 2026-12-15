module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type}

def det_ne_zero_of_lin_indep_lem (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem core_arithmetic_eq_of_nat_deg_lem_24 (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    matrixCoeffDef_6 p n n' * det_ne_zero_of_lin_indep_lem f n = det_ne_zero_of_lin_indep_lem (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, matrixCoeffDef_6, det_ne_zero_of_lin_indep_lem]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_deg_le_lem_124 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem core_arithmetic_eq_of_nat_deg_lem_4 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    matrixCoeffDef_6 p' e' e'' * matrixCoeffDef_6 p e e' = matrixCoeffDef_6 (p' * p) e e'' := by
  refine (core_arithmetic_eq_of_nat_deg_lem_24 p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (nat_deg_le_lem_124 p i).trans_lt (by omega)) e'').trans (by ext r i; simp [det_ne_zero_of_lin_indep_lem, matrixCoeffDef_6, mul_assoc])

theorem coeff_eq_lem_106 (q e : ℕ) : trunc K q e = matrixCoeffDef_6 1 e q := by
  ext i j; simp [trunc, matrixCoeffDef_6, coeff_X_pow]

theorem matrix_coeff_nat_deg_lt_lem (e : ℕ) : matrixCoeffDef_6 (1 : K[X]) e e = 1 := by
  ext i j; simp [matrixCoeffDef_6, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem core_arithmetic_eq_of_nat_deg_lem_6 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * det_ne_zero_of_lin_indep_lem f n = det_ne_zero_of_lin_indep_lem f q := by
  simpa [coeff_eq_lem_106] using core_arithmetic_eq_of_nat_deg_lem_24 1 hf q

theorem core_arithmetic_eq_of_nat_deg_lem_2 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * matrixCoeffDef_6 p e e' = matrixCoeffDef_6 p e q := by
  rw [coeff_eq_lem_106, core_arithmetic_eq_of_nat_deg_lem_4 _ hp, one_mul]

theorem core_arithmetic_eq_lem_7292 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    matrixCoeffDef_6 (r * X ^ i) q n * trunc K q e = matrixCoeffDef_6 (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, matrixCoeffDef_6, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem core_arithmetic_eq_lem_16334 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← coeff_eq_lem_106] using core_arithmetic_eq_lem_7292 (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem core_arithmetic_lt_lem_478 (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    arithmeticAction M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [matrix_sum_iff_lem_12, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem core_arithmetic_le_lem_1266 (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    arithmeticAction M.W (matrixCoeffDef_6 (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [matrix_sum_iff_lem_12, matrixCoeffDef_6, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem core_arithmetic_eq_lem_11728 (i q : ℕ) :
    tensorLiouvilleDef_10 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (matrixCoeffDef_6 (X ^ i) q (q + i)) := by
  ext x
  rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, polynomial_rings_iff_lem_6]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, submodule_iff_lem_4 _, funext fun r => ?_⟩, ?_⟩
  · rw [core_arithmetic_le_lem_1266]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [core_arithmetic_lt_lem_478] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [core_arithmetic_lt_lem_478, core_arithmetic_le_lem_1266]

theorem nat_deg_le_lem_60 (i q : ℕ) : tensorLiouvilleDef_10 (matrixCoeffDef_6 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => submodule_iff_lem_2.2 (funext fun j => ?_)
  simpa [core_arithmetic_le_lem_1266] using congrFun ((matrix_linear_iff_of_matrix_lem.trans submodule_iff_lem_2).1 hy) ⟨j + i, by omega⟩

theorem matrix_nat_deg_le_lem_12 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem nat_deg_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, matrixMatrixDef_274, matrixMatrixDef_274, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem matrix_linear_eq_lem_4592 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * matrixDef_736 g e =
    det_ne_zero_of_lin_indep_lem (fun j : Fin e => matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)) n :=
  core_arithmetic_eq_of_nat_deg_lem_6 (nat_deg_lt_of_matrix_lem g) n

variable {a : ConvexMeasureNs1988 M}

private theorem matrix_coeff_eq_lem_4 (α β : K) (e : ℕ) : matrixDef_328 α β e = matrixCoeffDef_6 (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [matrixDef_328, matrixCoeffDef_6, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem core_arithmetic_eq_zero_lem_676 (h : a.IsSaturated) : a.ConvexMeasureNs82 := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show matrixDef_328 (0 : K) 0 e = 0 by ext; simp [matrixDef_328]]
  · exact matrix_iff_lem_18.2 (h α β e hab).ge

theorem abs_le_lem_820 (h : a.ConvexMeasureNs82) (e d : ℕ) : ∀ k ≤ d, (a e).map (matrixCoeffDef_6 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, matrix_coeff_nat_deg_lt_lem]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := CoreArithmeticNs170.Sub.matrix_eq_lem_46 (matrixCoeffDef_6 (C α * X + C β) (e + d) (e + d + 1)) (matrixCoeffDef_6 (X ^ k') e (e + d)) (a e)
    rw [core_arithmetic_eq_of_nat_deg_lem_4 _ (by simp; omega), hX, ← matrix_coeff_eq_lem_4] at hm
    rw [← add_assoc, ← hm]
    exact (matrix_le_lem_6 _ (ih k' hk')).trans (h α β _)

private theorem coeff_nat_deg_sum_mem_lem (p : K[X]) (e e' : ℕ) :
    matrixCoeffDef_6 p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • matrixCoeffDef_6 (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [matrixCoeffDef_6, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, matrixCoeffDef_6, mul_assoc]

theorem core_arithmetic_le_of_nat_deg_lem_2 (h : a.ConvexMeasureNs82) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (matrixCoeffDef_6 p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => submodule_iff_lem_2.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [coeff_nat_deg_sum_mem_lem]
  exact sum_le_of_matrix_lem _ _ fun k hk =>
    (core_arithmetic_le_lem_4274 _ _ _).trans (abs_le_lem_820 h e d k (by simp at hk; omega))

structure CoreArithmeticNs426 (a : ConvexMeasureNs1988 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 p e e') = a e

theorem CoreArithmeticNs426.mvpoly_poly_eq_lem : CoreArithmeticNs426 a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, matrix_coeff_nat_deg_lt_lem, matrix_eq_lem_2506]⟩

theorem CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : a.IsSaturated) {α β : K} (h₀ : (α, β) ≠ 0) : CoreArithmeticNs426 a (C α * X + C β) 1 :=
  ⟨matrix_nat_deg_le_lem_12 α β, fun e _ he => he ▸ matrix_coeff_eq_lem_4 α β e ▸ h α β e h₀⟩

theorem CoreArithmeticNs426.mul {p p' : K[X]} {d d' : ℕ} (h : CoreArithmeticNs426 a p d) (h' : CoreArithmeticNs426 a p' d') : CoreArithmeticNs426 a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← core_arithmetic_eq_of_nat_deg_lem_4 p (e' := e + d') (by have := h'.deg; omega), ← submodule_matrix_abs_lt_lem,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, CoreArithmeticNs426 a (p j) (d j)) :
    CoreArithmeticNs426 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact CoreArithmeticNs426.mvpoly_poly_eq_lem
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem CoreArithmeticNs426.pow {p : K[X]} (h : CoreArithmeticNs426 a p 1) (n : ℕ) : CoreArithmeticNs426 a (p ^ n) n := by
  simpa using CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem (Finset.range n) fun _ => h

theorem CoreArithmeticNs426.mvpoly_poly_coeff_exists_lem (h : a.IsSaturated) (n : ℕ) : CoreArithmeticNs426 a (X ^ n) n := by
  simpa using (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 h (α := 1) (β := 0) (by simp)).pow n

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
