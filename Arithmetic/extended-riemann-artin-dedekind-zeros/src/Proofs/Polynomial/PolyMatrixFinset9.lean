module
public import Proofs.Matrix.MatrixDetFinsetIff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type}

def aux_sym_3327 (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem eq_of_poly_lem_270 (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    polyMatrixCoeffDef_3 p n n' * aux_sym_3327 f n = aux_sym_3327 (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3, aux_sym_3327]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem poly_le_lem_84 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem eq_of_poly_lem_68 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMatrixCoeffDef_3 p' e' e'' * polyMatrixCoeffDef_3 p e e' = polyMatrixCoeffDef_3 (p' * p) e e'' := by
  refine (eq_of_poly_lem_270 p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (poly_le_lem_84 p i).trans_lt (by omega)) e'').trans (by ext r i; simp [aux_sym_3327, polyMatrixCoeffDef_3, mul_assoc])

theorem aux_eq_lem_1625 (q e : ℕ) : trunc K q e = polyMatrixCoeffDef_3 1 e q := by
  ext i j; simp [trunc, polyMatrixCoeffDef_3, coeff_X_pow]

theorem aux_sym_7607 (e : ℕ) : polyMatrixCoeffDef_3 (1 : K[X]) e e = 1 := by
  ext i j; simp [polyMatrixCoeffDef_3, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem eq_of_poly_lem_71 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * aux_sym_3327 f n = aux_sym_3327 f q := by
  simpa [aux_eq_lem_1625] using eq_of_poly_lem_270 1 hf q

theorem eq_of_poly_lem_50 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMatrixCoeffDef_3 p e e' = polyMatrixCoeffDef_3 p e q := by
  rw [aux_eq_lem_1625, eq_of_poly_lem_68 _ hp, one_mul]

theorem eq_of_poly_lem_76 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    polyMatrixCoeffDef_3 (r * X ^ i) q n * trunc K q e = polyMatrixCoeffDef_3 (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem aux_eq_lem_10539 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← aux_eq_lem_1625] using eq_of_poly_lem_76 (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem aux_lt_lem_727 (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    aux_sym_47 M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [aux_sym_9294, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem poly_le_lem_39 (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    aux_sym_47 M.W (polyMatrixCoeffDef_3 (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [aux_sym_9294, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem aux_eq_lem_7542 (i q : ℕ) :
    aux_sym_254 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) := by
  ext x
  rw [iff_of_matrix_lem, aux_sym_334, aux_sym_206]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, aux_lem_554 _, funext fun r => ?_⟩, ?_⟩
  · rw [poly_le_lem_39]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [aux_lt_lem_727] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [aux_lt_lem_727, poly_le_lem_39]

theorem poly_eq_lem_42 (i q : ℕ) : aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => aux_sym_334.2 (funext fun j => ?_)
  simpa [poly_le_lem_39] using congrFun ((iff_of_matrix_lem.trans aux_sym_334).1 hy) ⟨j + i, by omega⟩

theorem poly_le_lem_183 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem poly_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, polyMatrixDef_9, polyMatrixDef_9, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem aux_lem_10940 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * matrixDef_277 g e =
    aux_sym_3327 (fun j : Fin e => polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)) n :=
  eq_of_poly_lem_71 (poly_lt_of_matrix_lem g) n

variable {a : AuxStruct302 M}

private theorem aux_sym_1805 (α β : K) (e : ℕ) : auxDef_4167 α β e = polyMatrixCoeffDef_3 (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [auxDef_4167, polyMatrixCoeffDef_3, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem aux_lem_21086 (h : a.aux_sym_305) : a.AuxNs387 := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show auxDef_4167 (0 : K) 0 e = 0 by ext; simp [auxDef_4167]]
  · exact iff_of_matrix_lem_7.2 (h α β e hab).ge

theorem aux_le_lem_3670 (h : a.AuxNs387) (e d : ℕ) : ∀ k ≤ d, (a e).map (polyMatrixCoeffDef_3 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, aux_sym_7607]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := AuxStruct26.Sub.aux_eq_lem_195 (polyMatrixCoeffDef_3 (C α * X + C β) (e + d) (e + d + 1)) (polyMatrixCoeffDef_3 (X ^ k') e (e + d)) (a e)
    rw [eq_of_poly_lem_68 _ (by simp; omega), hX, ← aux_sym_1805] at hm
    rw [← add_assoc, ← hm]
    exact (aux_lem_91 _ (ih k' hk')).trans (h α β _)

private theorem poly_finset_eq_lem (p : K[X]) (e e' : ℕ) :
    polyMatrixCoeffDef_3 p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • polyMatrixCoeffDef_3 (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [polyMatrixCoeffDef_3, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, polyMatrixCoeffDef_3, mul_assoc]

theorem le_of_poly_lem_65 (h : a.AuxNs387) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polyMatrixCoeffDef_3 p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => aux_sym_334.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [poly_finset_eq_lem]
  exact sum_le_of_matrix_finset_lem _ _ fun k hk =>
    (aux_le_lem_6595 _ _ _).trans (aux_le_lem_3670 h e d k (by simp at hk; omega))

structure AuxNs809 (a : AuxStruct302 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').aux_sym_254 (polyMatrixCoeffDef_3 p e e') = a e

theorem AuxNs809.aux_sym_62 : AuxNs809 a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, aux_sym_7607, aux_lem_27450]⟩

theorem AuxNs809.aux_sym_378 (h : a.aux_sym_305) {α β : K} (h₀ : (α, β) ≠ 0) : AuxNs809 a (C α * X + C β) 1 :=
  ⟨poly_le_lem_183 α β, fun e _ he => he ▸ aux_sym_1805 α β e ▸ h α β e h₀⟩

theorem AuxNs809.mul {p p' : K[X]} {d d' : ℕ} (h : AuxNs809 a p d) (h' : AuxNs809 a p' d') : AuxNs809 a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← eq_of_poly_lem_68 p (e' := e + d') (by have := h'.deg; omega), ← aux_eq_lem_255,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem AuxNs809.aux_decl_100 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, AuxNs809 a (p j) (d j)) :
    AuxNs809 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact AuxNs809.aux_sym_62
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem AuxNs809.pow {p : K[X]} (h : AuxNs809 a p 1) (n : ℕ) : AuxNs809 a (p ^ n) n := by
  simpa using AuxNs809.aux_decl_100 (Finset.range n) fun _ => h

theorem AuxNs809.aux_lem_139 (h : a.aux_sym_305) (n : ℕ) : AuxNs809 a (X ^ n) n := by
  simpa using (AuxNs809.aux_sym_378 h (α := 1) (β := 0) (by simp)).pow n

end AuxNs777
end aux_sym_10033
end aux_sym_4249
