import Proofs.PolynomialRings.CoreArithmeticNs2332AbsLeMatrix
import Proofs.LinearRecurrence.CoreArithmeticNs1196MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs1196
open Matrix PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.MatrixLinearNs2072
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24)
theorem core_arithmetic_exists_of_matrix_det_lem (D D' : PolynomialRingsNs280) (p : Matrix (Fin D.n) (Fin D'.n) ℚ) (N : ℕ) (s : IsPolynomialRingsNeZeroPred D) (s' : IsPolynomialRingsNeZeroPred D') (b : IsMatrixPrimeNormExistsPred4 D' D p N N)
    (k' : |(matrix_linear_mem_lem_2370 D'.L ℤ).det| ≤ N) :
    ∃ q, 0 < q ∧ q ≤ (N + 2) ^ 5 ∧ ∀ M, ∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 (M * q), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * M), matrixMatrixDef_106 γ * p = p * matrixMatrixDef_106 γ' := by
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
    exact Set.image_mono (mv γ⁻¹ _ (hz.core_arithmetic_eq_lem_90 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs1196
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 Int)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred IsAbsPropPred2 AbelianHeightsNs112)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_310 det_eq_lem_268 combinatorics_graph_eq_lem_684)
theorem core_arithmetic_ne_zero_of_matrix_lem_14 (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : F.IsAbsLtPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred)
    (fg : IsNormExistsPred60) (schemes_curves_eq_of_prime_lem_6 : IsDetAbsExistsPred4) (D H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : IsPolynomialRingsNeZeroPred D) (s' : IsPolynomialRingsNeZeroPred H) (b : IsMatrixPrimeNormExistsPred4 H D φ N X) :
    ∃ j : IsPolynomialRingsEqPred490 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ (∀ M w f, 3 ∣ M → D.ArtinGaloisNs1316 M w f → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ M', ∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M',
      matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → ∀ y ∈ H.X, j (arithmeticAction γ' y) ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ arithmeticAction γ' y) =
        H.detDef_26 (IsAbsPropPred2 H γ') y ^ (D.n / H.n * w) * (j y ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ y))) ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') →
      D.ArtinGaloisNs1316 M w f → H.ArtinGaloisNs1316 M' (D.n / H.n * w) fun y => j y ^ w * f (coreArithmeticDef_224 φ y)) ∧ ∀ M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ M' k f,
        CoreArithmeticNs40 D M w z Δ → 0 < M' → H.ArtinGaloisNs1316 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 φ y) := by
  obtain ⟨h, e0, -⟩ := matrix_linear_eq_zero_lem_1542 s' s b
  obtain ⟨u, u1, ⟨-, MatrixLinearNs2538, matrix_linear_eq_lem_2250, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := matrix_linear_prop_of_matrix_lem s' s b cn k sum_eq_lem_2258
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M' → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.ArtinGaloisNs1316 M w f → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ M', ∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' → ∀ y ∈ H.X,
      u (arithmeticAction γ' y) ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ arithmeticAction γ' y) = H.detDef_26 (IsAbsPropPred2 H γ') y ^ (e * w) * (u y ^ w * f (submoduleMatrixMatrixDef_2 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (wittMvpolyPolyDef_84 y m).2.1 γ (lm d g) γ' (((card_abs_eq_lem_4 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (submoduleMatrixMatrixDef_2 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have polynomial_rings_iff_lem_218 : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ') → D.ArtinGaloisNs1316 M w f →
      H.ArtinGaloisNs1316 M' (e * w) fun y => u y ^ w * f (coreArithmeticDef_224 φ y) := fun M M' w f d l a => ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H).mul_mem (pow_mem u1 w)
        (h.IsNormAbsExistsPred8 k a.1)) fun y _ => by simp [coreArithmeticDef_224, submoduleMatrixMatrixDef_2], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (wittMvpolyPolyDef_84 y m).1, law, polynomial_rings_iff_lem_218, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, MatrixLinearNs328, LinearRecurrenceNs110, polynomial_rings_lt_lem_158, -⟩ := E.pos
  obtain ⟨c, schemes_curves_eq_of_prime_lem_6⟩ := schemes_curves_eq_of_prime_lem_6 D.n
  obtain ⟨q, q0, -, schemes_curves_eq_of_prime_lem_6⟩ := schemes_curves_eq_of_prime_lem_6 D H φ (N + X + (matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs) le_rfl s s' ⟨MatrixLinearNs2072.matrix_linear_eq_lem_4126 b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (MatrixLinearNs1982.polynomial_rings_prop_lem_952 (mul_pos MatrixLinearNs328 q0) (LinearRecurrenceNs110.mul_right q)) (mul_pos e0 polynomial_rings_lt_lem_158) (fun i => MatrixLinearNs2118.core_arithmetic_iff_lem_556.2 (polynomial_rings_iff_lem_218 M _ w _ LinearRecurrenceNs110
    (fun γ' g => (schemes_curves_eq_of_prime_lem_6 M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.polynomial_rings_iff_lem_218 i))) fun k f F => ?_).2 _ _ k f
      (MatrixLinearNs1982.polynomial_rings_prop_lem_952 (mul_pos three_pos M0) (dvd_mul_right _ _)) (MatrixLinearNs2118.core_arithmetic_iff_lem_556.2 (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := wittSubspaceDef_24 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := closed_eq_lem_28 s' s b
  obtain ⟨𝒞, f1, f2, linear_recurrence_eq_lem_228⟩ := CombinatoricsGraphNs1064.Y.matrix_linear_exists_lem_316 red IsProdLePred14 cn h_step_hyp_5834 bp D (M * K) _ _ (mul_pos MatrixLinearNs328 K0) n
  rw [ws] at f2 linear_recurrence_eq_lem_228
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (submoduleMatrixMatrixDef_2 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, linear_recurrence_eq_lem_476, CoreArithmeticNs3954, ε, ε0, G2⟩ := linear_recurrence_eq_lem_228 a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((submoduleMatrixMatrixDef_2 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (submoduleMatrixMatrixDef_2 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.matrix_linear_exists_lem_198.1
    have c2 : (submoduleMatrixMatrixDef_2 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, val_fld_3528, O, -, IsMvpolyPolyIdealExistsPred44, -, ConvexMeasureNs388⟩ := coreArithmeticDef_1672 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := ConvexMeasureNs388 _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((core_arithmetic_eq_lem_4782 H).1 _ mvpoly_poly_coeff_le_lem_62).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) IsMvpolyPolyIdealExistsPred44))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := abs_le_of_matrix_lem_4 (E.int _ k₀ _ (mul_pos MatrixLinearNs328 K0) (PolynomialRingsNs1568.K.mvpoly_poly_weighted_homog_eq_lem_16 CoreArithmeticNs3954 w))
    refine ⟨|T| * ((|MatrixLinearNs2538| * (1 + |R|) ^ matrix_linear_eq_lem_2250) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, core_arithmetic_le_lem_5742, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have core_arithmetic_eq_lem_2118 := (matrix_sum_eq_zero_lem s' s b m).1 (p1 ▸ tr :)
    have mvpoly_poly_eq_lem_1986 := G2 _ x1 _ _ i0 tr
    have polynomial_rings_eq_lem_4406 := congrArg norm ((div_eq_iff (wittMvpolyPolyDef_84 x core_arithmetic_le_lem_5742).1).2 ((wittMvpolyPolyDef_84 x core_arithmetic_le_lem_5742).2.2 a a' _ _ y p1 (p2 i0) core_arithmetic_eq_lem_2118))
    have polynomial_rings_eq_lem_3516 : ‖(u x)⁻¹‖ ≤ |MatrixLinearNs2538| * (1 + |R|) ^ matrix_linear_eq_lem_2250 := (core_arithmetic_eq_lem_20322 x core_arithmetic_le_lem_5742).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have polynomial_rings_exists_lem_690 := hC _ tr.1
    rw [← t2 x core_arithmetic_le_lem_5742 (IsMvpolyPolyIdealExistsPred44 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 val_fld_3528).trans_le (p2 i0 j)) core_arithmetic_eq_lem_2118, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← polynomial_rings_eq_lem_4406, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have ConvexMeasureNs1902 := norm_nonneg (D.detDef_26 (D.e2 (a.sumDef_266 fun j => I * t j)) (submoduleMatrixMatrixDef_2 φ *ᵥ x))
    generalize ‖D.detDef_26 _ _‖ = J at mvpoly_poly_eq_lem_1986 ConvexMeasureNs1902 ⊢
    have core_arithmetic_le_lem_4402 : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (submoduleMatrixMatrixDef_2 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ linear_recurrence_eq_lem_476.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) linear_recurrence_eq_lem_476.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) mvpoly_poly_eq_lem_1986 w).trans ((norm_pow _ _).ge.trans (polynomial_rings_exists_lem_690.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [MatrixLinearNs2372.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4402 (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) polynomial_rings_eq_lem_3516 w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((card_abs_eq_lem_4 H 3).1 _).1 g').1
  have := (hC a ha _ (CombinatoricsGraphNs1064.Y.polynomial_rings_ne_zero_lem_158 i m) (((wittMvpolyPolyDef_84 y m).2.1 γ (lm (LinearRecurrenceNs110.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.detDef_26 (IsAbsPropPred2 H γ') y ^ (e * w) • u y ^ w • z (submoduleMatrixMatrixDef_2 φ *ᵥ y) from funext fun j =>
    law M w _ LinearRecurrenceNs110 (E.polynomial_rings_iff_lem_218 j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn i m).1)) k)
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
