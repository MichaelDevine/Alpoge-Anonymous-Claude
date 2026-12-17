module

public import Proofs.Matrix.MatrixDetSubmoduleIff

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
  ext i j
  simp only [Matrix.mul_apply, polyMatrixCoeffDef_3, aux_sym_3327]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem poly_le_lem_84 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem eq_of_poly_lem_68 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMatrixCoeffDef_3 p' e' e'' * polyMatrixCoeffDef_3 p e e' = polyMatrixCoeffDef_3 (p' * p) e e'' := by
  refine (eq_of_poly_lem_270 p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := poly_le_lem_84 p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem aux_eq_lem_1625 (q e : ℕ) : trunc K q e = polyMatrixCoeffDef_3 1 e q := by
  ext i j
  simp [trunc, polyMatrixCoeffDef_3, coeff_X_pow]

theorem aux_sym_7607 (e : ℕ) : polyMatrixCoeffDef_3 (1 : K[X]) e e = 1 := by
  ext i j
  simp [polyMatrixCoeffDef_3, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem eq_of_poly_lem_71 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * aux_sym_3327 f n = aux_sym_3327 f q := by
  simp only [aux_eq_lem_1625, eq_of_poly_lem_270 1 hf, one_mul]

theorem eq_of_poly_lem_50 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMatrixCoeffDef_3 p e e' = polyMatrixCoeffDef_3 p e q := by
  rw [aux_eq_lem_1625, eq_of_poly_lem_68 1 hp, one_mul]

theorem eq_of_poly_lem_76 (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    polyMatrixCoeffDef_3 (r * X ^ i) q n * trunc K q e = polyMatrixCoeffDef_3 (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), polyMatrixCoeffDef_3, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem aux_eq_lem_10539 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← aux_eq_lem_1625] using eq_of_poly_lem_76 (1 : K[X]) (i := 0) h e

theorem aux_eq_lem_7542 (i q : ℕ) :
    aux_sym_254 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMatrixCoeffDef_3 (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, aux_lem_554 _, funext fun r => ?_⟩
    simp only [aux_sym_9294, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (aux_sym_334.1 (iff_of_matrix_lem.1 hx)) ⟨r, hr⟩
      rw [aux_sym_9294, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_195, eq_of_poly_lem_50 (by simp [add_comm])]
    have : polyMatrixCoeffDef_3 (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, matrix_eq_lem_244]

theorem poly_eq_lem_42 (i q : ℕ) : aux_sym_254 (polyMatrixCoeffDef_3 (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  eq_of_poly_lem_5 (pow_ne_zero i X_ne_zero) q i (by simp)

theorem poly_le_lem_183 (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem poly_lt_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (polyMatrixDef_9 g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (poly_le_lem_183 (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem aux_lem_10940 (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * matrixDef_277 g e =
    aux_sym_3327 (fun j : Fin e => polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j)) n :=
  eq_of_poly_lem_71 (poly_lt_of_matrix_lem g) n

variable {a : AuxStruct302 M}

theorem aux_lem_21086 (h : a.aux_sym_305) : a.AuxNs387 := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : auxDef_4167 (0 : K) 0 e = 0 := by
      ext i j
      simp [auxDef_4167]
    rw [this, matrix_eq_lem_244]
    exact bot_le
  · exact iff_of_matrix_lem_7.2 (h α β e h₀).ge

theorem aux_le_lem_3670 (h : a.AuxNs387) (e d : ℕ) : ∀ k ≤ d, (a e).map (polyMatrixCoeffDef_3 (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show polyMatrixCoeffDef_3 (1 : K[X]) e (e + 0) = 1 from aux_sym_7607 e, AuxStruct26.Sub.aux_lem_78]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (polyMatrixCoeffDef_3 ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← eq_of_poly_lem_68 _ (e' := e + d) (by simp; omega), ← AuxStruct26.Sub.aux_eq_lem_195, ← aux_sym_1805]
      exact (aux_lem_91 _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem le_of_poly_lem_65 (h : a.AuxNs387) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polyMatrixCoeffDef_3 p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (polyMatrixCoeffDef_3 p 0 e') 0, matrix_eq_lem_244]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : polyMatrixCoeffDef_3 p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • polyMatrixCoeffDef_3 (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [polyMatrixCoeffDef_3, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMatrixCoeffDef_3, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact sum_le_of_matrix_finset_lem _ _ fun k hk => (aux_le_lem_6595 _ _ _).trans
    (aux_le_lem_3670 h e d k (by have := Finset.mem_range.1 hk; omega))

structure AuxNs809 (a : AuxStruct302 M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').aux_sym_254 (polyMatrixCoeffDef_3 p e e') = a e

theorem AuxNs809.aux_sym_62 : AuxNs809 a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), aux_sym_7607, AuxStruct26.Sub.aux_lem_27450]⟩

theorem AuxNs809.aux_sym_378 (h : a.aux_sym_305) {α β : K} (h₀ : (α, β) ≠ 0) : AuxNs809 a (C α * X + C β) 1 :=
  ⟨poly_le_lem_183 α β, by rintro e _ rfl; rw [← aux_sym_1805]; exact h α β e h₀⟩

theorem AuxNs809.mul {p p' : K[X]} {d d' : ℕ} (h : AuxNs809 a p d) (h' : AuxNs809 a p' d') : AuxNs809 a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← eq_of_poly_lem_68 p (e' := e + d') (by have := h'.deg; omega), ← aux_eq_lem_255,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem AuxNs809.pow {p : K[X]} (h : AuxNs809 a p 1) (n : ℕ) : AuxNs809 a (p ^ n) n := by
  induction n with
  | zero => simpa using AuxNs809.aux_sym_62
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem AuxNs809.aux_decl_100 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, AuxNs809 a (p j) (d j)) :
    AuxNs809 a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs809.aux_sym_62
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem AuxNs809.aux_lem_139 (h : a.aux_sym_305) (n : ℕ) : AuxNs809 a (X ^ n) n := by
  simpa using (AuxNs809.aux_sym_378 h (α := 1) (β := 0) (by simp)).pow n

end AuxNs777
end aux_sym_10033
end aux_sym_4249
