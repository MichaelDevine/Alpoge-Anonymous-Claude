module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma deriv_nat_deg_eq_lem_10 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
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

theorem matrix_nat_deg_eq_lem (r : ℕ) (B : R[X]) : (matrixDerivCoeffDef r B).Monic :=
  Matrix.charpoly_monic _

theorem matrix_card_nat_deg_eq_lem [Nontrivial R] (r : ℕ) (B : R[X]) : (matrixDerivCoeffDef r B).natDegree = r := by
  rw [matrixDerivCoeffDef, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem nat_deg_eq_lem_182 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (absDef_494 r B).Monic ∧ (absDef_494 r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [absDef_494]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (matrix_nat_deg_eq_lem r B) (matrix_card_nat_deg_eq_lem r B)
    rw [absDef_494]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem artin_galois_eq_of_nat_deg_lem_18 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : matrixDerivCoeffDef r (B.map f) = (matrixDerivCoeffDef r B).map f := by
  rw [matrixDerivCoeffDef, matrixDerivCoeffDef, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (deriv_nat_deg_eq_lem_10 hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem artin_galois_eq_of_nat_deg_lem_6 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : absDef_494 r (B.map f) = (absDef_494 r B).map f := by
  induction r generalizing B with
  | zero => simp [absDef_494]
  | succ r ih =>
    rw [absDef_494, absDef_494, artin_galois_eq_of_nat_deg_lem_18 hB hr,
      ih (matrix_nat_deg_eq_lem r B) (matrix_card_nat_deg_eq_lem r B), Polynomial.map_comp]

theorem artin_galois_eq_of_nat_deg_lem_2 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    absDef_94 r (B.map f) i = f (absDef_94 r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [absDef_94, Fin.cons_zero]
      rw [artin_galois_eq_of_nat_deg_lem_18 hB hr, artin_galois_eq_of_nat_deg_lem_6 (matrix_nat_deg_eq_lem r B) (matrix_card_nat_deg_eq_lem r B),
        eval_zero_map]
    | succ i =>
      simp only [absDef_94, Fin.cons_succ]
      rw [artin_galois_eq_of_nat_deg_lem_18 hB hr]
      exact ih (matrix_nat_deg_eq_lem r B) (matrix_card_nat_deg_eq_lem r B) i

end

private lemma artin_galois_eq_zero_of_deriv_nat_deg_lem_2 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (matrixDerivCoeffDef r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, h_le_hyp_5952⟩ := deriv_nat_deg_eq_lem_10 hB hr
  rw [matrixDerivCoeffDef, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with h_step_hyp_33764
  have h_step_hyp_52604 : D.eval b = 0 := by simp [h_step_hyp_33764, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at h_step_hyp_52604
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (h_le_hyp_5952.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have h_eq_hyp_310 : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, h_step_hyp_52604, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← h_eq_hyp_310, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq h_le_hyp_5952),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem artin_galois_exists_of_deriv_nat_deg_lem {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (absDef_494 r B)).eval b = 0) :
    ∃ i, (absDef_494 r B).eval b = absDef_94 r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, absDef_494] at hb
  | succ r ih =>
    have hS := matrix_nat_deg_eq_lem r B
    have h_step_hyp_39036 := matrix_card_nat_deg_eq_lem r B
    rw [absDef_494, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [absDef_494, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [absDef_94, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS h_step_hyp_39036 (B.eval b) (Or.inl (artin_galois_eq_zero_of_deriv_nat_deg_lem_2 hB hr hb))
      exact ⟨i.succ, by simp [absDef_94, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS h_step_hyp_39036 (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [absDef_94, hi]⟩

theorem mvpoly_poly_coeff_exists_lem_68 (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (absDef_494 r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, absDef_94 r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have IsPolyCoeffNatDegLePred6 := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have h_step_hyp_18768 : U.Monic := monic_X_pow_add IsPolyCoeffNatDegLePred6
  have log_height_abs_le_lem : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (absDef_494 r U).coeff j, absDef_94 r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have mvpoly_poly_coeff_eq_lem_106 : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← mvpoly_poly_coeff_eq_lem_106]
    rw [artin_galois_eq_of_nat_deg_lem_6 h_step_hyp_18768 log_height_abs_le_lem f, coeff_map]
    rfl
  · conv_lhs => rw [← mvpoly_poly_coeff_eq_lem_106]
    rw [artin_galois_eq_of_nat_deg_lem_2 h_step_hyp_18768 log_height_abs_le_lem f]
    rfl

end Arithmetic2.CurveReduction
