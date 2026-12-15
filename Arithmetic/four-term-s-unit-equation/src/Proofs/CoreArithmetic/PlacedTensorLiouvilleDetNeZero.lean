module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleBlocksMatrixLinearIff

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
  ext i j
  simp only [Matrix.mul_apply, matrixCoeffDef_6, det_ne_zero_of_lin_indep_lem]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_deg_le_lem_124 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem core_arithmetic_eq_of_nat_deg_lem_4 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    matrixCoeffDef_6 p' e' e'' * matrixCoeffDef_6 p e e' = matrixCoeffDef_6 (p' * p) e e'' := by
  refine (core_arithmetic_eq_of_nat_deg_lem_24 p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := nat_deg_le_lem_124 p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem coeff_eq_lem_106 (q e : ℕ) : trunc K q e = matrixCoeffDef_6 1 e q := by
  ext i j
  simp [trunc, matrixCoeffDef_6, coeff_X_pow]

theorem matrix_coeff_nat_deg_lt_lem (e : ℕ) : matrixCoeffDef_6 (1 : K[X]) e e = 1 := by
  ext i j
  simp [matrixCoeffDef_6, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem core_arithmetic_eq_of_nat_deg_lem_6 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * det_ne_zero_of_lin_indep_lem f n = det_ne_zero_of_lin_indep_lem f q := by
  simp only [coeff_eq_lem_106, core_arithmetic_eq_of_nat_deg_lem_24 1 hf, one_mul]

theorem core_arithmetic_eq_of_nat_deg_lem_2 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * matrixCoeffDef_6 p e e' = matrixCoeffDef_6 p e q := by
  rw [coeff_eq_lem_106, core_arithmetic_eq_of_nat_deg_lem_4 1 hp, one_mul]

theorem core_arithmetic_eq_lem_7292 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    matrixCoeffDef_6 (r * X ^ i) q n * trunc K q e = matrixCoeffDef_6 (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), matrixCoeffDef_6, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem core_arithmetic_eq_lem_16334 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← coeff_eq_lem_106] using core_arithmetic_eq_lem_7292 (1 : K[X]) (i := 0) h e

theorem core_arithmetic_eq_lem_11728 (i q : ℕ) :
    tensorLiouvilleDef_10 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (matrixCoeffDef_6 (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, submodule_iff_lem_4 _, funext fun r => ?_⟩
    simp only [matrix_sum_iff_lem_12, matrixCoeffDef_6, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx)) ⟨r, hr⟩
      rw [matrix_sum_iff_lem_12, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← matrix_iff_lem_18, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_of_nat_deg_lem_2 (by simp [add_comm])]
    have : matrixCoeffDef_6 (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [matrixCoeffDef_6, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, matrix_abs_lt_lem_54]

theorem nat_deg_le_lem_60 (i q : ℕ) : tensorLiouvilleDef_10 (matrixCoeffDef_6 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  matrix_linear_prop_of_nat_deg_lem_2 (pow_ne_zero i X_ne_zero) q i (by simp)

theorem matrix_nat_deg_le_lem_12 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem nat_deg_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (matrixMatrixDef_274 g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (matrix_nat_deg_le_lem_12 (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem matrix_linear_eq_lem_4592 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * matrixDef_736 g e =
    det_ne_zero_of_lin_indep_lem (fun j : Fin e => matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j)) n :=
  core_arithmetic_eq_of_nat_deg_lem_6 (nat_deg_lt_of_matrix_lem g) n

variable {a : ConvexMeasureNs1988 M}

theorem core_arithmetic_eq_zero_lem_676 (h : a.IsSaturated) : a.ConvexMeasureNs82 := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : matrixDef_328 (0 : K) 0 e = 0 := by
      ext i j
      simp [matrixDef_328]
    rw [this, matrix_abs_lt_lem_54]
    exact bot_le
  · exact matrix_iff_lem_18.2 (h α β e h₀).ge

theorem abs_le_lem_820 (h : a.ConvexMeasureNs82) (e d : ℕ) : ∀ k ≤ d, (a e).map (matrixCoeffDef_6 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show matrixCoeffDef_6 (1 : K[X]) e (e + 0) = 1 from matrix_coeff_nat_deg_lt_lem e, CoreArithmeticNs170.Sub.matrix_eq_lem]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (matrixCoeffDef_6 ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e + d) (by simp; omega), ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_coeff_eq_lem_4]
      exact (matrix_le_lem_6 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem core_arithmetic_le_of_nat_deg_lem_2 (h : a.ConvexMeasureNs82) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (matrixCoeffDef_6 p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (matrixCoeffDef_6 p 0 e') 0, matrix_abs_lt_lem_54]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : matrixCoeffDef_6 p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • matrixCoeffDef_6 (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [matrixCoeffDef_6, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, matrixCoeffDef_6, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact sum_le_of_matrix_lem _ _ fun k hk => (core_arithmetic_le_lem_4274 _ _ _).trans
    (abs_le_lem_820 h e d k (by have := Finset.mem_range.1 hk; omega))

structure CoreArithmeticNs426 (a : ConvexMeasureNs1988 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').tensorLiouvilleDef_10 (matrixCoeffDef_6 p e e') = a e

theorem CoreArithmeticNs426.mvpoly_poly_eq_lem : CoreArithmeticNs426 a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]⟩

theorem CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 (h : a.IsSaturated) {α β : K} (h₀ : (α, β) ≠ 0) : CoreArithmeticNs426 a (C α * X + C β) 1 :=
  ⟨matrix_nat_deg_le_lem_12 α β, by rintro e _ rfl; rw [← matrix_coeff_eq_lem_4]; exact h α β e h₀⟩

theorem CoreArithmeticNs426.mul {p p' : K[X]} {d d' : ℕ} (h : CoreArithmeticNs426 a p d) (h' : CoreArithmeticNs426 a p' d') : CoreArithmeticNs426 a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← core_arithmetic_eq_of_nat_deg_lem_4 p (e' := e + d') (by have := h'.deg; omega), ← submodule_matrix_abs_lt_lem,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem CoreArithmeticNs426.pow {p : K[X]} (h : CoreArithmeticNs426 a p 1) (n : ℕ) : CoreArithmeticNs426 a (p ^ n) n := by
  induction n with
  | zero => simpa using CoreArithmeticNs426.mvpoly_poly_eq_lem
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, CoreArithmeticNs426 a (p j) (d j)) :
    CoreArithmeticNs426 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoreArithmeticNs426.mvpoly_poly_eq_lem
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem CoreArithmeticNs426.mvpoly_poly_coeff_exists_lem (h : a.IsSaturated) (n : ℕ) : CoreArithmeticNs426 a (X ^ n) n := by
  simpa using (CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 h (α := 1) (β := 0) (by simp)).pow n

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
