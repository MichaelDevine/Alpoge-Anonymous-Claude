import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.MatrixLinear.PolynomialRingsNs736MatrixLinearLe
import Proofs.CoreArithmetic.NAbsLe420
import Proofs.MatrixLinear.RMatrixLinearEqPart4

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open Matrix PureShimura PureShimura.L
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)

theorem abs_le_lem_2064 {D : PolynomialRingsNs280} {R : ℕ} (hR : ContainsSpecialLinear R) (hn : D.n ≤ R) {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ}
    {P : matrixLinearDef_768 D.n} (hP : MatrixLinearNs1282 R P) (hr : D.PolynomialRingsNs6 P (1 / R) y) (o : D.ArtinGaloisNs1668 U y) (d : D.MatrixLinearNs80 U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → IsPolynomialRingsEqPred490 D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have mvpoly_poly_eq_lem_1986 : ∀ i, submoduleDef_248 (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have polynomial_rings_eq_lem_4406 : ∀ i, ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 (Pi.single i 1) - submoduleDef_248 (b i)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : CoreArithmeticNs1920 D.n ℤ := (of b)ᵀ with core_arithmetic_eq_lem_15176
  have r1 : ∀ x, matrixMatrixDef_80 v *ᵥ x ∈ matrixLinearDef_666 U := fun x => by
    rw [show matrixMatrixDef_80 v *ᵥ x = ∑ i, x i • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (b i)) by ext; simp [v, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrixMatrixDef_80, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (WittSubspaceNs26.matrix_linear_iff_lem_1258 (mvpoly_poly_eq_lem_1986 i))
  have r2 : ∀ x ∈ matrixLinearDef_666 U, (((N : ℝ) • 1 - matrixMatrixDef_80 v)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) *ᵥ x = 0 := fun x hx =>
    WittSubspaceNs26.submodule_mem_lem_98 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := WittSubspaceNs26.matrix_linear_mem_lem_958 ((N : ℚ) • submoduleDef_248 (Pi.single i 1) - submoduleDef_248 (b i)) a
      rw [polynomial_rings_eq_lem_4406 i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrixMatrixDef_80, h]) hx
  have matrix_linear_le_lem_238 : ((N : ℝ) • 1 - matrixMatrixDef_80 v)ᵀ * D.exp_norm_exists_lem_6 y * matrixMatrixDef_80 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (WittSubspaceNs26.submodule_mem_lem_222 o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (matrix_linear_mem_lem_2370 D.L ℝ)] at this
    rw [zero_mulVec, show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have MatrixLinearNs996 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have IsMatrixSumEqPred2 : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).1
  have u := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at matrix_linear_le_lem_238
  have s : (matrixMatrixDef_80 v)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * matrixMatrixDef_80 v := smul_right_injective _ MatrixLinearNs996.ne' (by
    have := congrArg transpose matrix_linear_le_lem_238
    simp only [transpose_smul, transpose_mul, IsMatrixSumEqPred2, transpose_transpose, ← mul_assoc] at this
    exact this.trans matrix_linear_le_lem_238.symm)
  have q : matrixMatrixDef_80 v * matrixMatrixDef_80 v = (N : ℝ) • matrixMatrixDef_80 v := by
    rw [← nonsing_inv_mul_cancel_left _ (matrixMatrixDef_80 v * matrixMatrixDef_80 v) u.isUnit, ← mul_assoc (D.exp_norm_exists_lem_6 y), ← s, ← matrix_linear_le_lem_238, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := PureShimura.R.card_le_of_matrix_lem_4 (e := (N : ℝ)⁻¹ • matrixMatrixDef_80 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ MatrixLinearNs996.ne'])
  have B := matrix_linear_le_lem_790 (Fin D.n) R hR (by simpa using hn) (D.exp_norm_exists_lem_6 y) (matrixMatrixDef_80 v) (matrixMatrixDef_80 P.1) (matrixMatrixDef_80 P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← PureShimura.R.matrix_det_abs_exists_lem, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [PureShimura.R.matrix_det_abs_exists_lem]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ MatrixLinearNs996.ne'] at linear_recurrence_eq_lem_500
      have : (k : ℝ) ≤ D.n := by exact_mod_cast linear_recurrence_eq_lem_486.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, linear_recurrence_eq_lem_500, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos MatrixLinearNs996 MatrixLinearNs996])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem matrix_linear_le_lem_1708 {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have matrix_linear_eq_lem_8308 : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (PureShimuraBounds.N.matrix_linear_mem_of_mvpoly_poly_lem_134 x)))

theorem matrix_linear_eq_lem_7296 {G : ℕ → ℕ} (g : PolynomialRingsNs712 G) : matrixLinearDef_298 G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := abs_le_lem_2064 hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (matrix_linear_le_lem_1708 hs.2.1.1).trans ((K.core_arithmetic_le_lem_2526 g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem matrix_linear_eq_lem_8758 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : matrixLinearDef_298 (IsCombinatoricsGraphLePred60 F) := matrix_linear_eq_lem_7296 (PureShimuraBounds.N.core_arithmetic_eq_lem_8354 g)

end PureShimuraBounds.PolynomialRingsNs736
