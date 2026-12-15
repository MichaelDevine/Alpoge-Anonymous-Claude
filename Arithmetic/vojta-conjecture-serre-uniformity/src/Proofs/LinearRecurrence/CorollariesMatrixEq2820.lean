module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries

private theorem matrix_eq_lem_2820 {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (core_arithmetic_eq_lem_15176 : ∀ j, v j ^ l = t) :
    Matrix.vandermonde v * matrixPrimeSumDef_2 l t = Matrix.diagonal v * Matrix.vandermonde v := by
  ext j i
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, matrixPrimeSumDef_2, Matrix.of_apply]
  by_cases h : (i : ℕ) + 1 < l
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro s _ hs
      have h1 : (s : ℕ) ≠ i + 1 := fun e => hs (Fin.ext e)
      have h2 : (i : ℕ) + 1 ≠ l := by omega
      simp [h1, h2]
    · simp
  · have artin_galois_eq_lem_4524 : (i : ℕ) + 1 = l := by omega
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · simp [artin_galois_eq_lem_4524, core_arithmetic_eq_lem_15176, hl.ne]
    · intro s _ hs
      have h1 : (s : ℕ) ≠ 0 := fun e =>   hs (Fin.ext e)
      have h2 : (s : ℕ) ≠ i + 1 := by     omega
      simp [h1, h2]
    · simp

private theorem matrix_eq_lem_1658 {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (core_arithmetic_eq_lem_15176 : ∀ j, v j ^ l = t) (n : ℕ) :
    Matrix.vandermonde v * matrixPrimeSumDef_2 l t ^ n = Matrix.diagonal v ^ n * Matrix.vandermonde v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, matrix_eq_lem_2820 hl v t core_arithmetic_eq_lem_15176, ← mul_assoc,
      ← pow_succ]

theorem poly_sum_eq_of_prod_lem {R : Type*} [CommRing R] [Algebra ℂ R] {l : ℕ}
    (hl : 0 < l) {x : ℂ} (hx : x ≠ 0) (g : Fin l → R) :
    ∏ j : Fin l, (Polynomial.X - Polynomial.C (∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x) ^ (r : ℕ) • g r)) =
    (mvpolyPolyMatrixDef_68 l (algebraMap ℂ R (x ^ l)) g).charpoly := by
  classical
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / l) with h_step_hyp_9616
  have hω : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hl.ne'
  set y : Fin l → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x with hy
  have h_step_hyp_25330 : ∀ j : Fin l, y j = ω ^ (j : ℕ) * x := by
    intro j
    simp only [hy, h_step_hyp_9616, ← Complex.exp_nat_mul]
    congr 2
    ring
  have artin_galois_eq_lem_3756 : ∀ j, y j ^ l = x ^ l := by
    intro j
    rw [h_step_hyp_25330, mul_pow, ← pow_mul, mul_comm (j : ℕ) l, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hinj : Function.Injective y := by
    intro i j h
    rw [h_step_hyp_25330, h_step_hyp_25330] at h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx h))
  set v : Fin l → R := fun j => algebraMap ℂ R (y j) with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : ∀ j, v j ^ l = algebraMap ℂ R (x ^ l) := by
    intro j
    simp only [h_step_hyp_52626, ← map_pow, artin_galois_eq_lem_3756]
  have hW : Matrix.vandermonde v = (algebraMap ℂ R).mapMatrix (Matrix.vandermonde y) := by
    ext i j
    simp [h_step_hyp_52626, Matrix.vandermonde_apply, map_pow]
  have diff_det_eq_of_matrix_lem_6 : IsUnit (Matrix.vandermonde v).det := by
    rw [hW, ← RingHom.map_det]
    exact (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)).map _
  set d : Fin l → R := fun j => ∑ r : Fin l, y j ^ (r : ℕ) • g r with hd
  have hD : Matrix.vandermonde v * mvpolyPolyMatrixDef_68 l (algebraMap ℂ R (x ^ l)) g =
      Matrix.diagonal d * Matrix.vandermonde v := by
    rw [mvpolyPolyMatrixDef_68, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, matrix_eq_lem_1658 hl v _ core_arithmetic_eq_lem_15176, Matrix.diagonal_pow,
      ← Matrix.smul_mul]
    rw [← Finset.sum_mul]
    congr 1
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp [hd, h_step_hyp_52626, Algebra.smul_def, map_pow, mul_comm]
    · simp
  have hN : mvpolyPolyMatrixDef_68 l (algebraMap ℂ R (x ^ l)) g =
      (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
    calc mvpolyPolyMatrixDef_68 l (algebraMap ℂ R (x ^ l)) g
        = (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v *
            mvpolyPolyMatrixDef_68 l (algebraMap ℂ R (x ^ l)) g := by
          rw [Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, one_mul]
      _ = (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
          rw [mul_assoc, hD, ← mul_assoc]
  have hconj := Matrix.charpoly_units_conj' ((Matrix.isUnit_iff_isUnit_det _).mpr diff_det_eq_of_matrix_lem_6).unit
    (Matrix.diagonal d)
  rw [IsUnit.unit_spec] at hconj
  rw [hN, hconj, Matrix.charpoly_diagonal]

end Corollaries
