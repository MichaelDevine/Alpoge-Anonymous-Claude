import Proofs.CoreArithmetic.MatrixLinearNs1676DetAbsExists
import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1940MatrixEq1324
import Proofs.CoreArithmetic.MatrixLinearNs806LinearRecurrenceEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinear1608

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs1196
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24)

theorem matrix_linear_eq_lem_3218 {n : ℕ} {A : CoreArithmeticNs1920 n ℝ} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  have k := map_isIntegral_int (algebraMap ℝ ℂ).mapMatrix h
  rw [← isIntegral_algebraMap_iff (B := ℂ), show algebraMap ℝ ℂ A.trace = ((algebraMap ℝ ℂ).mapMatrix A).trace from by simp [trace],
    trace_eq_sum_roots_charpoly]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun μ m => ?_
  obtain ⟨P, a, b⟩ := k
  have := spectrum.subset_polynomial_aeval _ (P.map (algebraMap ℤ ℂ)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [Polynomial.aeval_map_algebraMap, show Polynomial.aeval ((algebraMap ℝ ℂ).mapMatrix A) P = 0 from b] at this
  exact ⟨P, a, by_contra fun z => spectrum.mem_iff.1 this (by
    rw [sub_zero]; exact (Ne.isUnit ((Polynomial.eval_map _ μ).trans_ne z)).map _)⟩
theorem linear_recurrence_eq_lem_328 {R : Type} [Ring R] {e A : R} (i : e * e = e) (c : Commute e A) (h : IsIntegral ℤ A) : IsIntegral ℤ (e * A) := by
  obtain ⟨P, a, b⟩ := h
  have k : ∀ P : Polynomial ℤ, e * Polynomial.aeval (e * A) P = e * Polynomial.aeval A P := fun P => by
    simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, mul_smul_comm, c.mul_pow, ← mul_assoc, ← pow_succ', IsIdempotentElem.pow_succ_eq _ i]
  refine ⟨Polynomial.X * P, Polynomial.monic_X.mul a, (map_mul (Polynomial.aeval (e * A)) _ _).trans ?_⟩
  rw [Polynomial.aeval_X, congrArg (· * _) c.eq, mul_assoc, k, show Polynomial.aeval A P = 0 from b, mul_zero, mul_zero]
def MatrixLinearNs36 {l m : Type} (A : Matrix l m ℝ) : Prop := ∀ i j, A i j ∈ integralClosure ℤ ℝ
theorem MatrixLinearNs36.mul {l m o : Type} [Fintype m] {A : Matrix l m ℝ} {B : Matrix m o ℝ} (h : MatrixLinearNs36 A) (k : MatrixLinearNs36 B) : MatrixLinearNs36 (A * B) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem matrix_linear_iff_lem_600 {l m : Type} (A : Matrix l m ℤ) : MatrixLinearNs36 (A.map (Int.cast : ℤ → ℝ)) := fun _ _ => intCast_mem _ _
variable {D D' : PolynomialRingsNs280} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : CoreArithmeticNs1920 D.n ℝ}
theorem det_mem_lem_8 (a : MatrixLinearNs16 D e) : MatrixLinearNs36 (matrix_linear_mem_lem_2370 D.L ℝ * e) := fun i j => by
  have z : ∀ i, ad D.L ℝ (Pi.single i 1) = (D.L.c i).map (Int.castRingHom ℝ) := fun i => by simp [ad, Pi.single_apply]
  rw [show (matrix_linear_mem_lem_2370 D.L ℝ * e) i j = Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ e *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply],
    matrix_linear_eq_lem_12614, a.1.ad, ← mul_assoc, a.1, mul_assoc]
  refine matrix_linear_eq_lem_3218 (linear_recurrence_eq_lem_328 a.2.1 (Commute.mul_right (a.1 _).symm (a.1 _).symm) ?_)
  rw [z, z, ← Matrix.map_mul]
  exact map_isIntegral_int (Int.castRingHom ℝ).mapMatrix (Matrix.isIntegral _)
theorem matrix_linear_eventually_lem_2 (D : PolynomialRingsNs280) : (matrix_linear_mem_lem_2370 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * matrix_linear_mem_lem_2370 D.L ℝ = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) • 1 := by
  have := congrArg (Int.castRingHom ℝ).mapMatrix (adjugate_mul (matrix_linear_mem_lem_2370 D.L ℤ))
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at this
  exact this
theorem linear_recurrence_eq_lem_982 {π s} (a : MatrixLinearNs16 D e) (S : Sc D' D π e s) : matrix_linear_mem_lem_2370 D'.L ℝ * s = πᵀ * matrix_linear_mem_lem_2370 D.L ℝ := by
  have k : matrix_linear_mem_lem_2370 D'.L ℝ * (s * π) = πᵀ * matrix_linear_mem_lem_2370 D.L ℝ * π := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec v (_ * matrix_linear_mem_lem_2370 D.L ℝ), ← mulVec_mulVec _ πᵀ, dotProduct_mulVec u πᵀ, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, S.ad, S.ad,
      S.pm.1.ad, ← Matrix.mul_assoc _ _ s, trace_mul_comm _ s]
    simp only [← Matrix.mul_assoc]
    rw [← S.pm.1 u, Matrix.mul_assoc _ s π, Matrix.mul_assoc _ s π, mul_assoc _ (s * π) (s * π), S.pm.2.1]
  rw [← S.polynomial_rings_eq_lem_2330, ← S.mvpolyPolyIdealDef_138, ← Matrix.mul_assoc s, ← Matrix.mul_assoc, k, Matrix.mul_assoc, S.mvpolyPolyIdealDef_138, Matrix.mul_assoc, ← a.1.matrix_linear_mem_lem_2370, ← Matrix.mul_assoc,
    ← transpose_mul, S.tensor_liouville_eq_lem]
theorem den (s : IsPolynomialRingsNeZeroPred D) (s' : IsPolynomialRingsNeZeroPred D') (b : IsMatrixPrimeNormExistsPred4 D' D p N X) {q : ℕ} {P : Matrix _ _ ℤ} (coreArithmeticDef_660 : P.map (Int.cast : ℤ → ℝ) = (q : ℝ) • submoduleMatrixMatrixDef_2 p) {T : CoreArithmeticNs1920 D.n ℚ} {Z : CoreArithmeticNs1920 D'.n ℤ}
    (h : T * p = p * MatrixLinearNs806.matrixMatrixDef_106 Z) (c : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * T = T * ω) : ∃ B, MatrixLinearNs806.matrixMatrixDef_106 B = ((matrix_linear_mem_lem_2370 D.L ℤ).det * (matrix_linear_mem_lem_2370 D'.L ℤ).det * q ^ 2 : ℤ) • T := by
  obtain ⟨r, e, σ, a, e1, -, S, -⟩ := convexMeasureDef_26 s' s b
  have h' : submoduleMatrixMatrixDef_2 T * submoduleMatrixMatrixDef_2 p = submoduleMatrixMatrixDef_2 p * Z.map (Int.cast : ℤ → ℝ) := by
    rw [← matrix_eq_lem_2850, h, matrix_eq_lem_2850]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_intCast _)
  have k : (((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) * (matrix_linear_mem_lem_2370 D'.L ℤ).det * q ^ 2) • submoduleMatrixMatrixDef_2 T = ∑ i, (matrix_linear_mem_lem_2370 D.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (matrix_linear_mem_lem_2370 D.L ℝ * e i) *
      P.map (Int.cast : ℤ → ℝ) * Z.map (Int.cast : ℤ → ℝ) * (matrix_linear_mem_lem_2370 D'.L ℤ).adjugate.map (Int.cast : ℤ → ℝ) * (P.map (Int.cast : ℤ → ℝ))ᵀ * (matrix_linear_mem_lem_2370 D.L ℝ * e i) := by
    rw [← mul_one (submoduleMatrixMatrixDef_2 T), ← e1, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc (map _ _) (matrix_linear_mem_lem_2370 D.L ℝ), matrix_linear_eventually_lem_2, coreArithmeticDef_660, transpose_smul, Matrix.mul_assoc _ _ (matrix_linear_mem_lem_2370 D.L ℝ * e i), Matrix.smul_mul _ (submoduleMatrixMatrixDef_2 p)ᵀ, ← (a i).1.matrix_linear_mem_lem_2370,
      ← Matrix.mul_assoc (submoduleMatrixMatrixDef_2 p)ᵀ, ← transpose_mul, ← linear_recurrence_eq_lem_982 (a i) (S i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, one_mul]
    rw [← Matrix.mul_assoc _ (matrix_linear_mem_lem_2370 D'.L ℝ), matrix_linear_eventually_lem_2, ← Matrix.mul_assoc (submoduleMatrixMatrixDef_2 p), ← h', Matrix.mul_assoc, ← Matrix.mul_assoc (e i), matrix_linear_eq_lem_3062 c (a i).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.mul_assoc (submoduleMatrixMatrixDef_2 T), ← Matrix.mul_assoc (e i), (S i).mvpolyPolyIdealDef_138]
    exact congrArg (· • _) (by ring)
  choose B hB using fun i j => IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℝ)
    (x := (((matrix_linear_mem_lem_2370 D.L ℤ).det * (matrix_linear_mem_lem_2370 D'.L ℤ).det * q ^ 2 : ℤ) • T) i j)).1 (by
      have := sum_mem (t := Finset.univ) fun l _ => ((((((matrix_linear_iff_lem_600 (matrix_linear_mem_lem_2370 D.L ℤ).adjugate).mul (det_mem_lem_8 (a l))).mul (matrix_linear_iff_lem_600 P)).mul (matrix_linear_iff_lem_600 Z)).mul
        (matrix_linear_iff_lem_600 (matrix_linear_mem_lem_2370 D'.L ℤ).adjugate)).mul (matrix_linear_iff_lem_600 Pᵀ)).mul (det_mem_lem_8 (a l)) i j
      rw [← Matrix.sum_apply, transpose_map, ← k] at this
      convert (mem_integralClosure_iff ..).1 this using 1
      simp [submoduleMatrixMatrixDef_2, -zsmul_eq_mul]; simp))
  exact ⟨of B, Matrix.ext hB⟩
open MatrixLinearNs806.MatrixLinearNs1940 in
theorem matrix_linear_eq_lem_7170 {γ : matrixLinearDef_768 D.n} (d : 3 ∣ M) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * matrixMatrixDef_106 γ = matrixMatrixDef_106 γ * ω := fun ω w => by
  obtain ⟨a, b⟩ := ((card_abs_eq_lem_4 D M).1 γ).1 h
  obtain ⟨t, z, -, t0, complexAnalyticDef_58, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_184 ω ω
  have mvpolyPolyMvpolyDef_106 : ∀ A B : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs806.matrixMatrixDef_106 (A * B) = MatrixLinearNs806.matrixMatrixDef_106 A * MatrixLinearNs806.matrixMatrixDef_106 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have k : ∀ z, MatrixLinearNs942 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := artin_galois_eq_lem_9588 MatrixLinearNs806.linear_recurrence_eq_lem_228 (matrix_linear_eq_lem_5762 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => MatrixLinearNs806.artin_galois_eq_lem_6518) (fun _ _ => γ.mul_inv ▸ MatrixLinearNs806.artin_galois_eq_lem_6518) (MatrixLinearNs806.core_arithmetic_eq_lem_21510 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrix_linear_eq_lem_2678 (matrix_linear_eq_lem_3020 c) _, _, fun x => ?_, k z⟩) z (fun x =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ((mvpolyPolyMvpolyDef_106 ..).trans (Eq.trans ?_ (mvpolyPolyMvpolyDef_106 ..).symm))) _ (k z)
  · refine (MatrixLinearNs806.matrix_linear_eq_of_ideal_lem t0).1 ?_
    rw [← smul_mul_assoc, ← mul_smul_comm, ← complexAnalyticDef_58]
    refine (mvpolyPolyMvpolyDef_106 z γ.1).symm.trans (Eq.trans (congrArg _ ?_) (mvpolyPolyMvpolyDef_106 γ.1 z))
    conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
  · rw [complexAnalyticDef_58, show MatrixLinearNs806.matrixMatrixDef_106 (ad D.L ℤ x) = _ from MatrixLinearNs806.matrix_eq_lem_2750 D.L (Int.castRingHom ℚ) x, smul_mul_assoc, mul_smul_comm, w]

theorem schemes_curves_eq_of_prime_lem_6 : IsDetAbsExistsPred4 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, hq⟩ := matrix_linear_iff_lem_1012.1 b.1
  choose P coreArithmeticDef_660 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : PolynomialRingsNs280, (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun D z => det_ne_zero_lem_14 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, core_arithmetic_exists_lem_920⟩ : ∃ d, d = (matrix_linear_mem_lem_2370 D.L ℤ).det * (matrix_linear_mem_lem_2370 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (core_arithmetic_exists_lem_920 ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [core_arithmetic_exists_lem_920, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have mvpolyPolyMvpolyDef_106 : ∀ {n} (A B : CoreArithmeticNs1920 n ℤ), MatrixLinearNs806.matrixMatrixDef_106 (A * B) = MatrixLinearNs806.matrixMatrixDef_106 A * MatrixLinearNs806.matrixMatrixDef_106 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have witt_subspace_eq_lem_336 : ∀ {n}, MatrixLinearNs806.matrixMatrixDef_106 (1 : CoreArithmeticNs1920 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : CoreArithmeticNs1920 n ℤ), MatrixLinearNs806.matrixMatrixDef_106 (1 + t • A) = 1 + t • MatrixLinearNs806.matrixMatrixDef_106 A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (M * (3 * d.natAbs)), ∃ G, MatrixLinearNs774 (3 * M) G 1 ∧ MatrixLinearNs806.matrixMatrixDef_106 G * p = p * matrixMatrixDef_106 γ' ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * MatrixLinearNs806.matrixMatrixDef_106 G = MatrixLinearNs806.matrixMatrixDef_106 G * ω := fun γ' h => by
    choose Z z using (((card_abs_eq_lem_4 D' _).1 γ').1 h).2
    have e : matrixMatrixDef_106 γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • MatrixLinearNs806.matrixMatrixDef_106 (of Z) :=
      (congrArg MatrixLinearNs806.matrixMatrixDef_106 (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, MatrixLinearNs806.artin_galois_eq_lem_6518, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := ext s' (s := MatrixLinearNs806.matrixMatrixDef_106 (of Z)) fun ω w => (MatrixLinearNs806.matrix_linear_eq_of_ideal_lem (Nat.pos_of_ne_zero M0)).1 (by
      have := matrix_linear_eq_lem_7170 ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [submoduleMatrixMatrixDef_2] using congrArg (Rat.cast : ℚ → ℝ) (coreArithmeticDef_660 i j)) t1 t2
    have g : MatrixLinearNs806.matrixMatrixDef_106 (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← core_arithmetic_exists_lem_920, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := A γ' h
  obtain ⟨G', -, f2, linear_recurrence_eq_lem_228⟩ := A _ (inv_mem h)
  have artinGaloisDef_260 := (((card_abs_eq_lem_4 D' _).1 γ').1 h).1
  have core_arithmetic_eq_of_matrix_lem_184 := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := core_arithmetic_eq_of_matrix_lem_184 ((mvpolyPolyMvpolyDef_106 ..).trans ((matrix_linear_eq_of_mvpoly_poly_lem_8 b (fun ω w => by rw [← mul_assoc, coreArithmeticDef_2204 ω w, mul_assoc, linear_recurrence_eq_lem_228 ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show matrixMatrixDef_106 γ' * matrixMatrixDef_106 γ'⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans witt_subspace_eq_lem_336.symm))
  let γ : matrixLinearDef_768 D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.MatrixLinearNs2814 D.L (MatrixLinearNs806.matrixMatrixDef_106 G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (MatrixLinearNs806.matrixMatrixDef_106 G) ∘ₗ matrixDef_478 D.L ℚ)
      (LinearMap.mulRight ℚ (MatrixLinearNs806.matrixMatrixDef_106 G) ∘ₗ matrixDef_478 D.L ℚ ∘ₗ (MatrixLinearNs806.matrixMatrixDef_106 G).mulVecLin)) fun ω w x => by
    change MatrixLinearNs806.matrixMatrixDef_106 G * ad D.L ℚ _ = ad D.L ℚ (MatrixLinearNs806.matrixMatrixDef_106 G *ᵥ _) * MatrixLinearNs806.matrixMatrixDef_106 G
    rw [mulVec_mulVec _ _ ω, ← coreArithmeticDef_2204 ω w, ← mulVec_mulVec, (combinatoricsGraphDef_12 w).ad, (combinatoricsGraphDef_12 w).ad, ← mul_assoc, ← coreArithmeticDef_2204 ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (matrix_linear_eq_of_mvpoly_poly_lem_8 b (fun ω w => by rw [← mul_assoc, coreArithmeticDef_2204 ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, coreArithmeticDef_2204 ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show matrixMatrixDef_106 γ' * _ = _ from matrix_linear_eq_lem_11240 artinGaloisDef_260 x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.MatrixLinearNs2814 D.L G := fun x => core_arithmetic_eq_of_matrix_lem_184 ((mvpolyPolyMvpolyDef_106 ..).trans (Eq.trans (by
    rw [show MatrixLinearNs806.matrixMatrixDef_106 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) from MatrixLinearNs806.matrix_eq_lem_2750 D.L (Int.castRingHom ℚ) x, hm, ← MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974]
    exact congrArg (· * _) (MatrixLinearNs806.matrix_eq_lem_2750 D.L (Int.castRingHom ℚ) _).symm) (mvpolyPolyMvpolyDef_106 ..).symm))
  have sumDef_200 : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : matrixLinearDef_768 D.n) (g' : matrixLinearDef_768 D'.n), L.MatrixLinearNs2814 D.L g.1 → matrixMatrixDef_106 g * p = p * matrixMatrixDef_106 g' → g' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (M * (3 * d.natAbs)) → arithmeticAction g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : matrixLinearDef_768 n), submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 g) = artinGaloisDef_1108 ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : arithmeticAction g (coreArithmeticDef_224 p D'.y₀) = coreArithmeticDef_224 p (arithmeticAction g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show artinGaloisDef_1108 ℝ g * submoduleMatrixMatrixDef_2 p = submoduleMatrixMatrixDef_2 p * artinGaloisDef_1108 ℝ g' by
      simpa only [matrix_eq_lem_2850, r] using congrArg submoduleMatrixMatrixDef_2 e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (artinGaloisDef_1108 ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ sumDef_200, u⟩ (Set.forall_mem_image.2 fun _ c => L.MatrixLinearNs2814.matrix_linear_nonempty_lem_12 (fun x => ?_) (matrix_linear_eq_lem_8980 g).1 (matrix_linear_mem_lem_2604 c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((card_abs_eq_lem_4 D' _).1 g').1 m).1.2.le ⟨_, sumDef_200, rfl⟩))).symm
    rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg MatrixLinearNs806.MatrixLinearNs1940.card_iff_lem_18 (a (Pi.single i 1))
    rw [map_mul, map_mul, MatrixLinearNs806.MatrixLinearNs1940.matrix_sum_eq_lem_24, MatrixLinearNs806.MatrixLinearNs1940.matrix_sum_eq_lem_24, MatrixLinearNs806.MatrixLinearNs1940.matrix_eq_lem_1324, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← core_arithmetic_eq_lem_248 D.X, ← mul_inv_cancel γ, core_arithmetic_eq_lem_24950]
    exact Set.image_mono (mv γ⁻¹ _ (hz.core_arithmetic_eq_lem_90 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩

end PureShimura.MatrixLinearNs1676.CoreArithmeticNs1196
