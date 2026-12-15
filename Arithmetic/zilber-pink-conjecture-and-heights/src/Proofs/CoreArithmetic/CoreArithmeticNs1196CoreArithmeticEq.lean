import Proofs.LinearRecurrence.CoreArithmeticNs1196MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs1676CoreArithmeticNs2320
import Proofs.CoreArithmetic.MatrixLinearNs2072CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs1196
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24)
variable {D D' : PolynomialRingsNs280} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : CoreArithmeticNs1920 D.n ℝ}
theorem core_arithmetic_eq_lem_3180 : CoreArithmeticNs2320 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, hq⟩ := matrix_linear_iff_lem_1012.1 b.1
  choose P coreArithmeticDef_660 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : PolynomialRingsNs280, (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun D z => det_ne_zero_lem_14 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, core_arithmetic_exists_lem_920⟩ : ∃ d, d = (matrix_linear_mem_lem_2370 D.L ℤ).det * (matrix_linear_mem_lem_2370 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq core_arithmetic_exists_lem_920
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
    obtain ⟨_, c⟩ := core_arithmetic_exists_lem_212 s' (s := MatrixLinearNs806.matrixMatrixDef_106 (of Z)) fun ω w => (MatrixLinearNs806.matrix_linear_eq_of_ideal_lem (Nat.pos_of_ne_zero M0)).1 (by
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
