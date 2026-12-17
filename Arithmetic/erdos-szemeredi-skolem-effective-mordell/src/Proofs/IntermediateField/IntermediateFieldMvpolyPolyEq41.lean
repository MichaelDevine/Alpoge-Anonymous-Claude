module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma poly_alg_hom_eq_lem_19 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem poly_lem_35 (r : ℕ) (B : R[X]) : (polyMatrixAlgHomDef r B).Monic :=
  Matrix.charpoly_monic _

theorem poly_eq_lem_174 [Nontrivial R] (r : ℕ) (B : R[X]) : (polyMatrixAlgHomDef r B).natDegree = r := by
  rw [polyMatrixAlgHomDef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem poly_eq_lem_176 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (polyDef_189 r B).Monic ∧ (polyDef_189 r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [polyDef_189]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (poly_lem_35 r B) (poly_eq_lem_174 r B)
    rw [polyDef_189]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem eq_of_poly_ring_hom_lem_38 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : polyMatrixAlgHomDef r (B.map f) = (polyMatrixAlgHomDef r B).map f := by
  rw [polyMatrixAlgHomDef, polyMatrixAlgHomDef, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (poly_alg_hom_eq_lem_19 hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem eq_of_poly_ring_hom_lem_19 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : polyDef_189 r (B.map f) = (polyDef_189 r B).map f := by
  induction r generalizing B with
  | zero => simp [polyDef_189]
  | succ r ih =>
    rw [polyDef_189, polyDef_189, eq_of_poly_ring_hom_lem_38 hB hr,
      ih (poly_lem_35 r B) (poly_eq_lem_174 r B), Polynomial.map_comp]

theorem eq_of_poly_ring_hom_lem_6 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    polyEvalDef_6 r (B.map f) i = f (polyEvalDef_6 r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [polyEvalDef_6, Fin.cons_zero]
      rw [eq_of_poly_ring_hom_lem_38 hB hr, eq_of_poly_ring_hom_lem_19 (poly_lem_35 r B) (poly_eq_lem_174 r B),
        eval_zero_map]
    | succ i =>
      simp only [polyEvalDef_6, Fin.cons_succ]
      rw [eq_of_poly_ring_hom_lem_38 hB hr]
      exact ih (poly_lem_35 r B) (poly_eq_lem_174 r B) i

end

private lemma eval_eq_zero_of_poly_lem_5 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (polyMatrixAlgHomDef r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, h_step_21353⟩ := poly_alg_hom_eq_lem_19 hB hr
  rw [polyMatrixAlgHomDef, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with h_step_29743
  have h_step_46571 : D.eval b = 0 := by simp [h_step_29743, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at h_step_46571
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (h_step_21353.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have h_step_1963 : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, h_step_46571, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← h_step_1963, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq h_step_21353),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem eval_eq_of_poly_lem_30 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (polyDef_189 r B)).eval b = 0) :
    ∃ i, (polyDef_189 r B).eval b = polyEvalDef_6 r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, polyDef_189] at hb
  | succ r ih =>
    have hS := poly_lem_35 r B
    have h_step_34500 := poly_eq_lem_174 r B
    rw [polyDef_189, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [polyDef_189, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [polyEvalDef_6, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS h_step_34500 (B.eval b) (Or.inl (eval_eq_zero_of_poly_lem_5 hB hr hb))
      exact ⟨i.succ, by simp [polyEvalDef_6, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS h_step_34500 (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [polyEvalDef_6, hi]⟩

theorem mvpoly_poly_eq_lem_84 (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (polyDef_189 r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, polyEvalDef_6 r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have aux_sym_8921 := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have h_step_16576 : U.Monic := monic_X_pow_add aux_sym_8921
  have aux_sym_1276 : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (polyDef_189 r U).coeff j, polyEvalDef_6 r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have aux_sym_5060 : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← aux_sym_5060]
    rw [eq_of_poly_ring_hom_lem_19 h_step_16576 aux_sym_1276 f, coeff_map]
    rfl
  · conv_lhs => rw [← aux_sym_5060]
    rw [eq_of_poly_ring_hom_lem_6 h_step_16576 aux_sym_1276 f]
    rfl

end aux_sym_5167.aux_sym_3096
