import Proofs.CoreArithmetic.TMatrixLinearNs2008
set_option autoImplicit false
noncomputable section

namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 WittSubspaceNs304 MvpolyPolyAnalyticStruct4 IsDetLogAbsExistsPred ComplexAnalyticNs64)
open CoreArithmeticNs3740 (CutOutInWeight)
open CoreArithmeticNs3740.J (core_arithmetic_iff_lem_556)
variable {D₀ : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} {t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : WittSubspaceNs1120}

theorem log_le_lem_222 {N q a b ν L e : ℕ} (MatrixLinearNs996 : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (h_lt_hyp_206 : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have linear_recurrence_eq_lem_486 : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul linear_recurrence_eq_lem_486 ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) linear_recurrence_eq_lem_486 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem abs_ne_zero_lem_140 (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyAnalyticStruct4 S) (hk : IsDetLogAbsExistsPred) (IsIntegralExistsPred : MatrixLinearNs1676.IdealSubmodulePrimeStruct2) (abs_lt_lem_58 : MatrixLinearNs1676.IsAbsExistsPred218) (cut : CutOutInWeight D₀ y₀ t₀) (matrixLinearDef_666 : IsMvpolyPolyIrredExistsPred t₀ n w₀)
    (tac_step_4 : CoreArithmeticNs2920 t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, MatrixLinearNs1734 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : PolynomialRingsNs280) p q, MatrixLinearNs2008 t₀ n D ι (s 0) t M → ArtinGaloisNs636 w₀ S C₀ D t M (s 0) w z → MatrixLinearNs2008 t₀ n D' ι' (s 0) t' M' →
      ArtinGaloisNs636 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → IsPolynomialRingsNeZeroPred E → E.n = D.n → IsMatrixPrimeNormExistsPred4 D' E p 1 (s 1) →
      (∀ finrank_submodule_exists_of_card_zmod_lem y, WittSubspaceNs304 E p t' finrank_submodule_exists_of_card_zmod_lem → ArtinGaloisNs2186 D' t' (s 11) y → ArtinGaloisNs2186 E finrank_submodule_exists_of_card_zmod_lem (s 12) (coreArithmeticDef_224 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', MatrixLinearNs1734 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 (s' 5) d ∧ ∀ η, E.MatrixLinearNs62 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.ComplexAnalyticNs154 j ∧
            CoreArithmeticNs6 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (coreArithmeticDef_224 (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, IsIntegralExistsPred⟩ := IsIntegralExistsPred D₀ y₀ t₀ cut n
  obtain ⟨c₃, abs_lt_lem_58⟩ := abs_lt_lem_58 n
  obtain ⟨C₁, matrixLinearDef_666⟩ := matrixLinearDef_666
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 artinGaloisDef_678 en bp up q0 lq
  obtain ⟨-, deriv_norm_integral_le_lem_2, h_step_hyp_17070, -, -, -, MvpolyPolyCardStruct14, ln⟩ := a
  obtain ⟨h_le_hyp_9628, h_le_hyp_9062, h_step_hyp_534, ex', h_lt_hyp_1108, -, h_log_card_le_hyp_20, -⟩ := a'
  have := Q.core_arithmetic_mem_lem_6 0 1
  have := Q.core_arithmetic_mem_lem_6 1 2
  have := Q.core_arithmetic_mem_lem_6 2 3
  have := Q.core_arithmetic_mem_lem_6 3 4
  have := Q.core_arithmetic_mem_lem_6 4 5
  have := Q.core_arithmetic_mem_lem_6 5 6
  have := Q.core_arithmetic_mem_lem_6 6 7
  have := Q.core_arithmetic_mem_lem_6 7 12
  have := Q.core_arithmetic_mem_lem_6 12 18
  have := Q.core_arithmetic_mem_lem_6 18 21
  have := Q.core_arithmetic_mem_lem_6 21 23
  have := Q.core_arithmetic_mem_lem_6 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨finrank_submodule_exists_of_card_zmod_lem, h_step_hyp_17430⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_exists_lem_460 D' E p 1 (s 1) t' h_le_hyp_9628 artinGaloisDef_678 bp fun i => (ex' i).2
  have abs_le_lem_1766 : MatrixLinearNs2008 t₀ n E (p * ι') (s 1) finrank_submodule_exists_of_card_zmod_lem 3 := ⟨artinGaloisDef_678, en.trans_le deriv_norm_integral_le_lem_2, det_lt_lem_14 (matrix_linear_prop_of_matrix_lem_84 h_le_hyp_9628 h_step_hyp_534 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (h_step_hyp_17430 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (h_step_hyp_17430 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨h_prime_spectrum_hyp_2, prod_eq_lem_152, prop_fld_264, -, h_step_hyp_42364, mvpolyPolyDef_420⟩ := tac_step_4 E _ _ _ _ abs_le_lem_1766
  obtain ⟨coreArithmeticDef_222, ⟨h_step_hyp_29578, lE, LE⟩, pE⟩ := mvpolyPolyDef_420 _ (Q.mvpolyPolyDef_12 1).deriv_norm_integral_le_lem_2 le_rfl
  obtain ⟨coreArithmeticDef_430, ⟨β, lam, CoreArithmeticNs2332⟩, -⟩ := g.2.2 _ (Q.mvpolyPolyDef_12 1).deriv_norm_integral_le_lem_2 (show s 0 ≤ s 1 by omega)
  obtain ⟨h_step_hyp_36246, -, h_step_hyp_38368⟩ := g'.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl
  obtain ⟨k, abs_exists_lem_148, v, integralDef_28, matrixDef_726, core_arithmetic_eq_lem_15176⟩ : MatrixLinearNs466 E finrank_submodule_exists_of_card_zmod_lem 3 (s 13) (s 3) fun y => CoreArithmeticNs86 (s 23) (prop_fld_264 y) := pE 12
  change CoreArithmeticNs40 E 3 h_prime_spectrum_hyp_2 prop_fld_264 (s 2) at coreArithmeticDef_222
  change CoreArithmeticNs40 D M w z (s 2) at coreArithmeticDef_430
  obtain ⟨A, iA, norm_le_lem⟩ := IsIntegralExistsPred E _ _ finrank_submodule_exists_of_card_zmod_lem artinGaloisDef_678 abs_le_lem_1766.2.1 abs_le_lem_1766.2.2.1 abs_le_lem_1766.2.2.2.1 (E.core_arithmetic_eq_of_matrix_lem_476 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨core_arithmetic_iff_lem_556.2 integralDef_28, matrixDef_726⟩
  replace iA : CoreArithmeticNs3740.MatrixLinearNs974 E (s 4) A := ⟨iA.1, iA.2.1, MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 iA.2.2 (Q.p 3 4 (by omega))⟩
  have abs_exists_lem_12 := bp.2.2.2.2.1
  have polynomialRingsDef_92 := h_step_hyp_17070.2.2.2.2.1
  have bp' : IsMatrixPrimeNormExistsPred4 D' E (A * p) (s 4) (s 4) := det_lt_lem_14 (matrix_linear_prop_of_matrix_lem_84 artinGaloisDef_678 bp (matrix_linear_eq_of_det_abs_lem_2 iA.1 iA.2.2 abs_exists_lem_12)) (by omega) (by omega)
  obtain ⟨q', j₁, witt_subspace_eq_lem_336, core_arithmetic_prop_lem_3842, hj, ideal_zmod_eventually_lem, polynomial_rings_iff_lem_218, it⟩ := abs_lt_lem_58 E D' (A * p) (s 4) abs_le_lem_1766.2.1 artinGaloisDef_678 h_le_hyp_9628 bp'
    (h_step_hyp_534.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace core_arithmetic_prop_lem_3842 := core_arithmetic_prop_lem_3842.trans (Q.p 4 5 (by omega))
  have complexAnalyticDef_42 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [complexAnalyticDef_42] at polynomial_rings_iff_lem_218 it
  generalize D.n / D'.n = e at e0 le polynomial_rings_iff_lem_218 it ⊢
  obtain ⟨-, -, -, h_step_hyp_1430, h_step_hyp_44310⟩ := coreArithmeticDef_222.pos
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, h_step_hyp_60446⟩ := coreArithmeticDef_430.pos
  obtain ⟨-, -, -, h_le_hyp_8910, h_step_hyp_51664⟩ := h_step_hyp_36246.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have log_sum_prod_exists_lem := Q.m 2 3 (a := e) (b := h_prime_spectrum_hyp_2) (by omega) (by omega)
  have MatrixLinearNs328 : 0 < M' * (3 * q') := by positivity
  have y' := h_step_hyp_534.2.2.2.1 _ cut.matrix_linear_eq_lem_14106.2.2.2
  have sz : MatrixLinearNs466 D' t' (3 * q') (s 11) (s 4) fun y => CoreArithmeticNs86 (s 23) (j₁ y ^ h_prime_spectrum_hyp_2 • prop_fld_264 (coreArithmeticDef_224 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, polynomial_rings_iff_lem_218 3 k v integralDef_28, ⟨_, y', mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem _ y')) (by
      rwa [matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776 p])⟩, fun y o nz => matrix_eq_lem_132 (core_arithmetic_eq_lem_15176 _ (by
        rw [matrix_linear_eq_of_matrix_lem_776]
        exact (up finrank_submodule_exists_of_card_zmod_lem y h_step_hyp_17430 o).matrix_linear_eq_lem_120 iA abs_exists_lem_12 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (ideal_zmod_eventually_lem y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_eq_hyp_6890, matrix_linear_mem_lem_1776, MatrixLinearNs352⟩ := matrixLinearDef_666 _ (Q.coreArithmeticDef_1216 Q (fun _ => le_rfl) 6 17).deriv_norm_integral_le_lem_2 D' ι' t' (M' * (3 * q')) ⟨h_le_hyp_9628, h_le_hyp_9062,
    det_lt_lem_14 h_step_hyp_534 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', MatrixLinearNs328, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * h_prime_spectrum_hyp_2) w' prod_eq_lem_152 r' (fun y => j₁ y ^ h_prime_spectrum_hyp_2 • prop_fld_264 (coreArithmeticDef_224 (A * p) y)) z' M' _ (mul_pos e0 h_step_hyp_1430) g'.1
    (show _ ≤ s 6 by omega) (fun i => witt_subspace_eq_lem_1516 (polynomial_rings_iff_lem_218 3 h_prime_spectrum_hyp_2 _ (coreArithmeticDef_222.polynomial_rings_iff_lem_218 i)) (dvd_mul_left _ _)) h_step_hyp_36246 (dvd_mul_right _ _)
    (fun f => it 3 h_prime_spectrum_hyp_2 prod_eq_lem_152 prop_fld_264 _ _ w' f coreArithmeticDef_222 MatrixLinearNs328) (((sz.core_arithmetic_eq_lem_240 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).core_arithmetic_eq_lem_264 matrix_linear_le_of_matrix_lem_2
      ((h_step_hyp_38368 11).core_arithmetic_eq_lem_240 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).core_arithmetic_eq_lem_240 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, polynomial_rings_ne_zero_lem_172 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change CombinatoricsGraphNs186 (s 24) d₁ at matrix_linear_mem_lem_1776
  simp only [smul_smul] at MatrixLinearNs352
  obtain ⟨matrix_linear_prop_lem_860, h_step_hyp_57800, h_step_hyp_47378, dA⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_of_det_abs_lem iA.1 abs_exists_lem_12 iA.2.2
  replace h_step_hyp_47378 := h_step_hyp_47378.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_eq_hyp_9594⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_step_hyp_1430
  obtain ⟨c', -⟩ := matrix_linear_le_lem_368 D'
  obtain ⟨IsSumEqPred54, -⟩ := matrix_linear_le_lem_368 E
  refine ⟨h_prime_spectrum_hyp_2, h_step_hyp_1430, by omega, fun N s' Q' MatrixLinearNs996 l1 sqrtNormIntegralDef => ?_⟩
  have WittSubspaceWeightNs10 : 0 < q * N * matrix_linear_prop_lem_860 := by positivity
  obtain ⟨ν, h_lt_hyp_206, h_step_hyp_33076, co⟩ := mvpoly_poly_tot_deg_exists_lem_18 D E r prod_eq_lem_152 M 3 w h_prime_spectrum_hyp_2 z prop_fld_264 _ _ WittSubspaceWeightNs10 coreArithmeticDef_430 coreArithmeticDef_222 g.2.1 h_step_hyp_42364
  obtain ⟨d₂, h_eq_hyp_630, matrix_linear_ne_zero_lem_38, T1⟩ := hk D E r prod_eq_lem_152 M 3 w h_prime_spectrum_hyp_2 z prop_fld_264 (s 2) β h_step_hyp_29578 lam lE (s 18) _ ν deriv_norm_integral_le_lem_2 (by omega) (by omega)
    (polynomialRingsDef_92.trans (Int.ofNat_le.2 (by omega))) (abs_exists_lem_12.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) WittSubspaceWeightNs10 h_lt_hyp_206 coreArithmeticDef_430 coreArithmeticDef_222
    (mvpoly_poly_eq_lem_244 CoreArithmeticNs2332 (Q.p 2 5 (by omega)) le_rfl) (mvpoly_poly_eq_lem_244 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.core_arithmetic_mem_lem_6 0 1
  have := Q'.core_arithmetic_mem_lem_6 1 2
  have := Q'.core_arithmetic_mem_lem_6 2 3
  have := Q'.core_arithmetic_mem_lem_6 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * matrix_linear_prop_lem_860 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have linear_recurrence_eq_lem_486 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le polynomialRingsDef_92)
    have linear_recurrence_eq_lem_500 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le abs_exists_lem_12)
    generalize (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs = a at h_step_hyp_33076 linear_recurrence_eq_lem_486
    generalize (matrix_linear_mem_lem_2370 E.L ℤ).det.natAbs = b at h_step_hyp_33076 linear_recurrence_eq_lem_500
    have mvpoly_poly_eq_lem_1986 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have polynomial_rings_eq_lem_4406 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have polynomial_rings_eq_lem_3516 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have matrixLinearDef_900 := log_le_lem_222 (b := a * b * (M * 3)) (e := D.n ^ 2) MatrixLinearNs996 q0 h_step_hyp_57800 h_lt_hyp_206 (h_step_hyp_33076.trans_eq (by simp only [mul_assoc])) sqrtNormIntegralDef
    generalize a * b * (M * 3) = c at polynomial_rings_eq_lem_4406 matrixLinearDef_900
    generalize D.n ^ 2 = f at polynomial_rings_eq_lem_3516 matrixLinearDef_900
    have polynomial_rings_exists_lem_690 := Q'.m 1 2 (a := 2 * (q + s' 0 + matrix_linear_prop_lem_860) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + matrix_linear_prop_lem_860) + c) * f = u at polynomial_rings_exists_lem_690 matrixLinearDef_900
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 WittSubspaceWeightNs10) (Nat.one_le_cast.2 h_lt_hyp_206))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl matrixLinearDef_900) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + matrix_linear_prop_lem_860 + u) + 2) (by omega))
  have core_arithmetic_le_lem_1308 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace matrix_linear_mem_lem_1776 := W.MatrixLinearNs852.mono matrix_linear_mem_lem_1776 core_arithmetic_le_lem_1308
  replace matrix_linear_ne_zero_lem_38 := W.MatrixLinearNs852.mono matrix_linear_ne_zero_lem_38 lb
  have h_le_hyp_10052 : ((w' + e * h_prime_spectrum_hyp_2 : ℕ) : ℝ) * s' 3 + (h_prime_spectrum_hyp_2 + w : ℕ) * s' 3 ≤ s' 5 := by
    have mvpoly_poly_eq_lem_1986 := Q'.m 3 4 (a := w' + e * h_prime_spectrum_hyp_2) (b := s' 3) (by omega) (by omega)
    have polynomial_rings_eq_lem_4406 := Q'.m 3 4 (a := h_prime_spectrum_hyp_2 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_eq_hyp_630) (pow_ne_zero _ h_eq_hyp_6890), W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul (W.MatrixLinearNs852.pow matrix_linear_ne_zero_lem_38 _) (W.MatrixLinearNs852.pow matrix_linear_mem_lem_1776 _)) h_le_hyp_10052,
    fun η h_step_hyp_9884 val_fld_6522 => ?_⟩
  have i' := artin_galois_le_lem_3078 h_step_hyp_9884 (MatrixLinearNs1676.MatrixLinearNs2072.det_eq_lem_346 iA.1)
  have d' := artin_galois_exists_lem_330 (mul_pos q0 MatrixLinearNs996) h_step_hyp_57800 val_fld_6522 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have PolynomialRingsNs1402 := matrix_linear_eq_lem_6332 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ h_prime_spectrum_hyp_2) (show CoreArithmeticNs6 D'.X _ d₂ h_prime_spectrum_hyp_2 w
    (fun y => j (coreArithmeticDef_224 (A * p) y) • z (coreArithmeticDef_224 (η * A⁻¹) (coreArithmeticDef_224 (A * p) y))) fun y => prop_fld_264 (coreArithmeticDef_224 (A * p) y) from
      ⟨fun i => polynomial_rings_eq_lem_2402 (T1.1 i) bp'.2.2.2.1, fun i => polynomial_rings_eq_lem_2402 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_eq_hyp_9594, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, coreArithmeticDef_224 (η * A⁻¹) (coreArithmeticDef_224 (A * p) y) = coreArithmeticDef_224 (η * p) y := fun y => by
    rw [← matrix_linear_eq_of_matrix_lem_776, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.ConvexMeasureSitesNs.det_mem_lem_28 iA.1)]
  simp only [smul_smul, e1] at PolynomialRingsNs1402
  rw [show h_prime_spectrum_hyp_2 * (e * w) = w * (e * h_prime_spectrum_hyp_2) by ring]
  exact ⟨_, (submoduleMatrixDef D').mul_mem ((submoduleMatrixDef D').smul_mem ((submoduleMatrixDef D').pow_mem hj w) ρ') (polynomial_rings_eq_of_matrix_lem_22 L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 c' IsSumEqPred54
    (L.submodule_abs_mem_lem_16 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    matrix_linear_lt_lem_376 (matrix_linear_prop_lem_196 (matrix_linear_lt_lem_376 PolynomialRingsNs1402 lb) (matrix_linear_lt_lem_376 MatrixLinearNs352 core_arithmetic_le_lem_1308) matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776 h_step_hyp_1430 polynomial_rings_lt_lem_158 h_le_hyp_8910 (mul_pos e0 h_step_hyp_1430)) h_le_hyp_10052⟩

theorem IsCoreArithmeticExistsPred22 (cut : CutOutInWeight D₀ y₀ t₀) (tac_step_4 : CoreArithmeticNs2920 t₀ n w₀ S C₀) (D : PolynomialRingsNs280) (M : ℕ) : ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ∀ ι X, IsPolynomialRingsNeZeroPred D →
    D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, MatrixLinearNs2008 t₀ n D ι₀ (X + n) t M ∧ ArtinGaloisNs636 w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, MatrixLinearNs2008 t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_exists_lem_460 D₀ D ι X X t₀ cut.matrix_linear_eq_lem_14106.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, det_lt_lem_14 c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, MatrixLinearNs2008 t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := tac_step_4 D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => have l := Nat.find_min' h (ad ι X a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 => (h ⟨_, ad ι X a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148⟩).elim⟩

theorem top (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsMatrixLinearEqPred862 := by
  rintro S matrix_linear_le_of_matrix_lem_2 em polynomial_rings_eq_lem_2330 zp IsSchemesCurvesNeZeroPred10 mvpoly_poly_tot_deg_exists_lem_18 la ch hk re fa IsIntegralExistsPred abs_lt_lem_58 D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : CutOutInWeight D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, polynomial_rings_lt_lem_158, zp⟩ := core_arithmetic_exists_lem_1056 zp cr n
  have polynomial_rings_eq_lem_2330 := core_arithmetic_eq_lem_10614 (n := n) matrix_linear_le_of_matrix_lem_2 polynomial_rings_eq_lem_2330 cut
  have em := artin_galois_exists_lem_1028 em cut polynomial_rings_lt_lem_158 zp
  have matrixLinearDef_666 := core_arithmetic_eq_zero_lem_902 matrix_linear_le_of_matrix_lem_2 re zp em (core_arithmetic_eq_lem_10492 matrix_linear_le_of_matrix_lem_2 zp polynomial_rings_eq_lem_2330)
  obtain ⟨C₀, tac_step_4⟩ := core_arithmetic_exists_lem_1322 matrix_linear_le_of_matrix_lem_2 IsSchemesCurvesNeZeroPred10 cut.matrix_linear_eq_lem_14106.2.1 zp polynomial_rings_eq_lem_2330 em matrixLinearDef_666 (val_le_of_submodule_lem_8 matrix_linear_le_of_matrix_lem_2 la (core_arithmetic_eq_lem_10492 matrix_linear_le_of_matrix_lem_2 zp polynomial_rings_eq_lem_2330))
  obtain ⟨C₁, h_step_hyp_20846, abs_ne_zero_lem_140⟩ := abs_ne_zero_lem_140 matrix_linear_le_lem_368 matrix_linear_le_of_matrix_lem_2 mvpoly_poly_tot_deg_exists_lem_18 hk IsIntegralExistsPred abs_lt_lem_58 cut matrixLinearDef_666 tac_step_4
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using IsCoreArithmeticExistsPred22 cut tac_step_4
  obtain ⟨c, hc⟩ := matrix_linear_mem_lem_2738 (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070 M0 LinearRecurrenceNs110 MvpolyPolyCardStruct14 => ?_⟩
  obtain ⟨s, Q, s0, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ : ∃ s, MatrixLinearNs1734 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', MatrixLinearNs1734 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨cont_eq_lem_10 _ (X + n), matrix_linear_eq_lem_2042, rfl, fun L l =>
    ⟨_, (matrix_linear_eq_lem_2042 (Y := X + n + ⌈L⌉₊)).mvpolyPolyDef_12 24, matrix_linear_eq_lem_2042.suppSumProdDef le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (matrix_linear_eq_lem_2042.core_arithmetic_mem_lem_6 0 24))), hc X L l⟩⟩
  have := Q.core_arithmetic_mem_lem_6 0 1
  have := Q.core_arithmetic_mem_lem_6 1 2
  have := Q.core_arithmetic_mem_lem_6 2 3
  have := Q.core_arithmetic_mem_lem_6 3 4
  have := Q.core_arithmetic_mem_lem_6 4 11
  have := Q.core_arithmetic_mem_lem_6 11 17
  have := Q.core_arithmetic_mem_lem_6 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 0 le_rfl
    have := Q'.core_arithmetic_mem_lem_6 0 7
    rw [add_zero] at core_arithmetic_le_lem_1308
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast core_arithmetic_le_lem_1308)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070 M0 LinearRecurrenceNs110 MvpolyPolyCardStruct14
  rw [s0] at a g
  obtain ⟨coreArithmeticDef_430, ⟨β, lam, CoreArithmeticNs2332⟩, -⟩ := g.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl
  refine ⟨⟨w, core_arithmetic_le_lem_3348 coreArithmeticDef_430 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_le_hyp_9628 h_step_hyp_534 h_lt_hyp_1108 h_step_hyp_14064 h_log_card_le_hyp_20 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) deriv_norm_integral_le_lem_2 (by omega) coreArithmeticDef_430 β lam (s 17) (Nat.cast_nonneg _)
      (mvpoly_poly_eq_lem_244 CoreArithmeticNs2332 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have convexMeasureDef_642 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ convexMeasureDef_642
    exact ⟨σ, 𝔇, β, h, exp_le_lem_670 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl sqrtNormIntegralDef) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans core_arithmetic_le_lem_1308), h2⟩
  by_cases mvpoly_poly_det_exists_lem_2 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.MatrixLinearNs852.mono W.MatrixLinearNs852.mvpoly_poly_eq_lem (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (mvpoly_poly_det_exists_lem_2 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_le_hyp_9628 (mvpoly_poly_det_exists_lem_2.trans deriv_norm_integral_le_lem_2) h_step_hyp_534 h_lt_hyp_1108 h_step_hyp_14064 h_log_card_le_hyp_20
  rw [s0] at a' g'
  obtain ⟨-, -, -, abelianHeightsDef_260, lw⟩ := coreArithmeticDef_430.pos
  obtain ⟨-, -, -, h_step_hyp_36454, lw'⟩ := (g'.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X deriv_norm_integral_le_lem_2 h_step_hyp_36044 h_le_hyp_9628 h_step_hyp_534.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos mvpoly_poly_det_exists_lem_2 (Nat.pos_of_ne_zero fun z => h_le_hyp_9628.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have complex_analytic_eq_lem_634 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => abs_ne_zero_lem_140 s Q.deriv_norm_integral_le_lem_2 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (det_lt_lem_14 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun finrank_submodule_exists_of_card_zmod_lem y x ⟨l', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ =>
      ArtinGaloisNs2186.mono ((f2 p hp).2.2.2.1 t' finrank_submodule_exists_of_card_zmod_lem _ l' y x mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516) complex_analytic_eq_lem_634) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have val_iff_lem_160 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp val_iff_lem_160
  have mvpoly_poly_eq_lem_1986 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have polynomial_rings_eq_lem_4406 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_step_hyp_36454, mul_pos p0 (mul_pos e0 abelianHeightsDef_260), polynomial_rings_eq_lem_4406.trans (by omega), fun N MatrixLinearNs996 => ?_⟩
  obtain ⟨s', Q', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ (Real.log_natCast_nonneg N)
  choose! d d0 mvpoly_poly_tot_deg_le_lem_236 hd using fun p hp => hm p hp N s' Q'.deriv_norm_integral_le_lem_2 MatrixLinearNs996 l1 sqrtNormIntegralDef
  have := Q'.core_arithmetic_mem_lem_6 0 5
  have := Q'.core_arithmetic_mem_lem_6 5 6
  have hT : ∀ T ⊆ 𝓓, CombinatoricsGraphNs186 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.MatrixLinearNs852.mono (W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem T d _ fun p m => mvpoly_poly_tot_deg_le_lem_236 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.MatrixLinearNs852.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have core_arithmetic_le_lem_2090 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) core_arithmetic_le_lem_1308
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow zp μ) core_arithmetic_le_lem_2090, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, h_step_hyp_9884, rfl, val_fld_6522⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := val_iff_lem_160 p hp
  refine (hd p hp η h_step_hyp_9884 val_fld_6522).imp fun j T => ⟨T.1, ?_⟩
  have T1 := matrix_linear_le_lem_570 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have abs_exists_lem_148 := Nat.le_mul_of_pos_left k (m0 p hp)
  have MatrixLinearNs352 := matrix_linear_le_lem_570 (core_arithmetic_eq_lem_12598 T1 (Nat.pos_of_mul_pos_left p0)) (W.MatrixLinearNs852.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le abs_exists_lem_148]) core_arithmetic_le_lem_2090)
  rwa [← pow_add, Nat.sub_add_cancel abs_exists_lem_148, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at MatrixLinearNs352

end PureShimura.PolynomialRingsNs1568.T
