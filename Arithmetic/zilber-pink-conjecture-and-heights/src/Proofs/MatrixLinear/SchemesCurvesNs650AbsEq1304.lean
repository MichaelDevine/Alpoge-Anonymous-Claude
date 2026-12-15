import Proofs.CoreArithmetic.MatrixLinearNs1368MvpolyPolyLe
import Proofs.PolynomialRings.SchemesCurvesNs650DetEqMatrix

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.SchemesCurvesNs650
open MvPolynomial W V K Matrix PolynomialRingsNs632
open LinearRecurrenceNs124 (MvpolyPolyStruct30 exp_norm_le_lem_38)
open PolynomialRingsNs1122 (matrix_linear_le_lem_2452)
open MatrixLinearNs2372.F (AlgebraicNumbers)
theorem abs_eq_lem_1304 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {e a b c : ℕ} (_ : e ≤ submoduleAbsDef_18) (_ : a ≤ submoduleAbsDef_18) (_ : b ≤ submoduleAbsDef_18) (_ : c ≤ submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 20 submoduleAbsDef_18) fun x => matrixMatrixDef_114 e a b c x := by
  simp only [matrixMatrixDef_114, polynomial_rings_eq_lem_3516, primeDef]
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
theorem abs_eq_lem_1538 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {a b : ℕ} (_ : a ≤ submoduleAbsDef_18) (_ : b ≤ PureShimuraBounds.A 20 submoduleAbsDef_18) : PureShimuraBounds.MatrixLinearNs1368.PolynomialRingsNs1260 (PureShimuraBounds.A 21 submoduleAbsDef_18) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_60 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.pm abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.tensorPower abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.matrixLinearDef_1376 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.submoduleAbsDef_2 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_eq_lem_192 abs_lt_lem_418 | exact PureShimuraBounds.MatrixLinearNs1368.core_arithmetic_ne_zero_lem_70 abs_lt_lem_418 | apply PureShimuraBounds.MatrixLinearNs1368.suppCoeffSumDef_2 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | (apply PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred; assumption) | assumption) | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)
end PureShimura.PolynomialRingsNs1568.H.SchemesCurvesNs650
namespace PureShimura.PolynomialRingsNs1568.H.SchemesCurvesNs650
open MvPolynomial W V K Matrix PolynomialRingsNs632
open LinearRecurrenceNs124 (MvpolyPolyStruct30 exp_norm_le_lem_38)
open PolynomialRingsNs1122 (matrix_linear_le_lem_2452)
open MatrixLinearNs2372.F (AlgebraicNumbers)
set_option maxHeartbeats 800000 in
theorem matrix_linear_exists_lem_644 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (bs : IsConvexMeasureEqPred2) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (matrix_linear_eq_lem_6810 : IsNormSumProdLtPred) {n : ℕ} (h0 : n ≤ submoduleAbsDef_18)
    (absDef_436 : ∀ e ≤ n, ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsTendstoInjExistsPred => h e) c) (ch : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : PolynomialRingsNs1568.IsPolynomialRingsExistsPred436 => h n) c)
    (norm_le_lem_972 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : IsPolynomialRingsNeZeroPred46 => h n) c) (matrixLinearDef_900 : ∀ e ≤ n, ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : LogStruct6 => h e (e + 2)) c) :
    ∃ c ≤ PureShimuraBounds.A 21 submoduleAbsDef_18, PureShimuraBounds.MatrixLinearNs1368.IsMvpolyPolyCardExistsPred10 (fun h : H.IsCardTotDegValExistsPred => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, norm_le_lem_972⟩ := norm_le_lem_972
  choose! c₂ s₂ absDef_436 using absDef_436
  choose! c₄ s₄ matrixLinearDef_900 using matrixLinearDef_900
  replace ch := fun D => ch D
  replace norm_le_lem_972 := fun D => norm_le_lem_972 D
  obtain ⟨h_step_hyp_20200, s₅, h₅⟩ : ∃ c ≤ PureShimuraBounds.A 20 submoduleAbsDef_18, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |matrixMatrixDef_114 e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => abs_eq_lem_1304 abs_lt_lem_418 (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ PureShimuraBounds.A 21 submoduleAbsDef_18, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ h_step_hyp_20200| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, abs_eq_lem_1538 abs_lt_lem_418 s₁ s₅, PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B constantZero ⟨l1, convexMeasureDef_642, S, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ => ?_⟩
  have en : deriv_eq_zero_lem D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 abs_lt_lem_418
  obtain ⟨cd, cc⟩ := ex matrix_linear_le_of_matrix_lem_2 l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, h_eq_hyp_6890, h_dvd_hyp_244, polynomial_rings_eq_lem_5398⟩, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, polynomial_rings_iff_lem_290⟩, ⟨h, -, -, core_arithmetic_iff_lem_736⟩, d₂, h_eq_hyp_630, h_step_hyp_23818, h_step_hyp_49908⟩ := ch D r M w z Δ hn hM E β lam
    B constantZero ⟨l1, convexMeasureDef_642, S, ⟨sqrtNormIntegralDef.1, fun k u => sqrtNormIntegralDef.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, core_arithmetic_le_lem_1308⟩ {D.y₀} (by simpa using CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      matrixMatrixDef_114 (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ (c₄ (deriv_eq_zero_lem D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch sqrtNormIntegralDef core_arithmetic_le_lem_1308
  obtain ⟨-, M0, -, polynomial_rings_lt_lem_158, wr'⟩ := E.pos
  replace matrix_linear_le_lem_512 := matrix_linear_le_lem_512 _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, matrix_linear_eq_lem_10522, val_fld_5902, core_arithmetic_le_lem_5828⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1040 p2 (fun z => matrix_linear_le_lem_512 (by rw [z, map_zero])) core_arithmetic_ne_zero_lem_70
  obtain ⟨U, q₀, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := absDef_436 _ en p Y (Y + Y) p0 (matrix_linear_eq_lem_10522.trans (Nat.cast_le.1 (p1.trans core_arithmetic_le_lem_1694))) (by positivity)
    fun μ => MatrixLinearNs852.mono (val_fld_5902 μ) (by linarith)
  obtain ⟨q, hq⟩ := IsWittSubspaceLtPred2 wittMvpolyPolyDef_84
  obtain ⟨T, T', t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := core_arithmetic_eq_lem_17920 U u1 (c := (Y + 2) ^ c₂ (deriv_eq_zero_lem D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast core_arithmetic_eq_lem_20322 i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have core_arithmetic_le_lem_4728 : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, artin_galois_le_lem_2152, e1⟩ : ∃ A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ AlgebraicNumbers) ∧ ∀ y, coreArithmeticDef_2880 z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ coreArithmeticDef_2880 z A y := fun y => by rw [e1, core_arithmetic_le_lem_4728]
  have primeSpectrumIdealPrimeSpectrumDef_10 : ∀ y ∈ D.X, deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y = deriv_dvd_lem D β s y := fun y m => by
    rw [funext e2, det_eq_of_matrix_lem_38 cc (fun j => (witt_subspace_eq_lem_2006 E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have IsPolynomialRingsExistsPred146 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have sumDef_106 : w * (deriv_eq_zero_lem D + 1) + 1 ≤ Y * (deriv_eq_zero_lem D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have cardDef_120 : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ deriv_eq_zero_lem D * (Y + 2) ^ c₂ (deriv_eq_zero_lem D) + (Y + (Y + Y) + 2) ^ c₂ (deriv_eq_zero_lem D) := by positivity
  have polynomial_rings_not_lem_24 : (0 : ℝ) ≤ Y + (Y * (deriv_eq_zero_lem D + 1) + 1) * (deriv_eq_zero_lem D + 1 + (Y + 2) ^ c₂ (deriv_eq_zero_lem D)) := by positivity
  have up : ∀ k a, k ≤ Y * (deriv_eq_zero_lem D + 1) + 1 → CombinatoricsGraphNs12 D.X B₁ k a s → CombinatoricsGraphNs12 D.X (polynomial_rings_eq_lem_3516 (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) Y) k a (coreArithmeticDef_2880 z A) := fun k a l u => by
    have := (exp_norm_le_lem_38 _ _ _ _ _ _ k 1 a s (coreArithmeticDef_2880 z A) one_pos u).1 fun j => exp_card_abs_le_lem_2 (coeff_abs_le_lem_20 (T j) fun i => (matrix_linear_le_lem_2088 j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine matrix_linear_le_lem_2452 this (le_add_of_nonneg_of_le n1 (add_le_add core_arithmetic_le_lem_1694 ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace polynomial_rings_eq_lem_5398 := fun i => up _ _ (Nat.le_add_left _ _) (polynomial_rings_eq_lem_5398 i)
  replace h_step_hyp_49908 := exp_card_abs_le_lem_2 (up _ _ sumDef_106 h_step_hyp_49908) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (primeSpectrumIdealPrimeSpectrumDef_10 y m)
  have artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred z A := fun i => polynomial_rings_eq_lem_5642 (polynomial_rings_eq_lem_5398 i) h_eq_hyp_6890
  have mvpolyPolyAbsDef_50 := sum_mem_lem_1720 lam (mvpoly_poly_weighted_homog_eq_lem_16 (witt_subspace_prop_lem_530 pr E l1 A) w)
  have artin_galois_exists_lem_488 : ∀ {B d}, CombinatoricsGraphNs186 B d → d ∈ AlgebraicNumbers := fun h => mvpoly_poly_coeff_ne_zero_lem_18 ⟨_, h.1⟩
  have matrix_linear_eq_lem_4104 : 0 ≤ polynomial_rings_eq_lem_3516 (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) Y := add_nonneg n1 polynomial_rings_not_lem_24
  have sz : ∀ j, MatrixLinearNs466 (polynomial_rings_eq_lem_3516 (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) Y) (primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right polynomial_rings_not_lem_24) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h_eq_hyp_6208 : Y * (deriv_eq_zero_lem D + 1) + 1 ≤ primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have core_arithmetic_le_lem_4244 : ∀ k ≤ Y * (deriv_eq_zero_lem D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [matrixMatrixDef_114, show primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ (Y : ℝ) = (primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ Y : ℕ) by simp [primeDef]] at h_val_hyp_172
  generalize primeDef (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) c₃ Y = Q at *
  generalize polynomial_rings_eq_lem_3516 (deriv_eq_zero_lem D) (c₂ (deriv_eq_zero_lem D)) Y = B₃ at *
  have IsMvpolyPolyCoeffNeZeroPred := fun y (v : MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) y) k (t : AlgebraicNumbers) (o : Option _) f =>
    norm_le_lem_972 D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) y artin_galois_mem_lem_526 M0 dvd_rfl f
      (v.core_arithmetic_eq_lem_300 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, artin_galois_le_lem_2152 j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.ArtinGaloisNs1316 M (w * 1) fun x => t * z x i := fun t i => sum_mem_lem_1720 t ((mul_one w).symm ▸ E.polynomial_rings_iff_lem_218 i)
  have matrixLinearDef_936 : ∀ y, MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) y → lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero convexMeasureDef_642 (pow_ne_zero w (primeSpectrumIdealPrimeSpectrumDef_10 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 ▸ right_ne_zero_of_mul (core_arithmetic_iff_lem_736 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 ▸ matrix_linear_le_lem_512)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62))
  have := PolynomialRingsNs2178.IsZmodLePred10
  have := PolynomialRingsNs2178.matrixDef_390 (Option (Fin r)) AlgebraicNumbers
  obtain ⟨y₀, v₀⟩ : ∃ y, MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) y :=
    cc.polynomial_rings_eq_of_inj_prod_lem _ (mvpoly_poly_tot_deg_exists_lem_30 (algebraMap AlgebraicNumbers ℂ) fun o : Option _ => o.rec mvpolyPolyAbsDef_50.1.1 fun i => (E.polynomial_rings_iff_lem_218 i).1.1)
  obtain ⟨s0, ind, abelianHeightsDef_526⟩ := IsMvpolyPolyCoeffNeZeroPred y₀ v₀ _ ⟨_, artin_galois_exists_lem_488 h_step_hyp_23818⟩ none (sum_mem_lem_1720 _ mvpolyPolyAbsDef_50)
  have al : ∀ i o, ArtinGaloisNs2632 Q (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y₀)) (coreArithmeticDef_1360 w z β A lam d₁ d₂ i y₀ o) ∧ CombinatoricsGraphNs884 B₃ Q (coreArithmeticDef_1360 w z β A lam d₁ d₂ i y₀ o) (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := polynomial_rings_eq_lem_3818 h_step_hyp_49908 v₀.1 s0
      exact ⟨convex_measure_le_lem_1734 (abelianHeightsDef_526 (polynomial_rings_eq_lem_356 a)).1 (core_arithmetic_le_lem_4244 _ sumDef_106), a.le le_rfl (sumDef_106.trans h_eq_hyp_6208)⟩
    · have a := polynomial_rings_eq_lem_3818 (polynomial_rings_eq_lem_5398 i) v₀.1 s0
      have b := ((IsMvpolyPolyCoeffNeZeroPred y₀ v₀ 1 ⟨_, artin_galois_exists_lem_488 h_dvd_hyp_244⟩ (some i) (f1 _ i)).2.2 (polynomial_rings_eq_lem_356 a)).1
      rw [pow_one] at a b
      exact ⟨convex_measure_le_lem_1734 b (core_arithmetic_le_lem_4244 _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans h_eq_hyp_6208)⟩
    · exact ⟨convex_measure_le_lem_1734 (poly_eq_lem_238 j).1 ((Nat.le_add_left _ _).trans h_eq_hyp_6208), (poly_eq_lem_238 j).2.le matrix_linear_eq_lem_4104 ((Nat.le_add_left _ _).trans h_eq_hyp_6208)⟩
  have artin_galois_eq_lem_252 := div_ne_zero (mul_ne_zero h_eq_hyp_630 (matrixLinearDef_936 y₀ v₀)) (pow_ne_zero (w * (deriv_eq_zero_lem D + 1) + 1) s0)
  have IsNormLePred22 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • coreArithmeticDef_2880 z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact polynomial_rings_iff_lem_290.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), core_arithmetic_le_lem_4728, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => matrixLinearDef_900 _ en _ (coreArithmeticDef_1360 w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le h_eq_hyp_6208, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le sumDef_106)).trans h_eq_hyp_6208, matrix_linear_eq_lem_4104⟩, ⟨ind, artin_galois_eq_lem_252⟩, al i,
      fun j => ⟨sz j, polynomial_rings_ne_zero_of_mvpoly_poly_lem_120 ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      sum_eq_of_diff_lem bs deriv_norm_integral_le_lem_2 pr matrix_linear_eq_lem_6810 cc E artin_galois_mem_lem_526 IsNormLePred22 (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((core_arithmetic_iff_lem_736 y m).trans (by rw [← primeSpectrumIdealPrimeSpectrumDef_10 y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (deriv_eq_zero_lem D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((core_arithmetic_le_lem_5828 _).trans ((congrArg (eval · P) (matrix_linear_lt_lem_352 (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (abs_ne_zero_lem_34 artin_galois_le_lem_2152 (artin_galois_exists_lem_488 h_dvd_hyp_244) (artin_galois_exists_lem_488 h_step_hyp_23818) v₀ s0) artin_galois_eq_lem_252 fun o => (al i o).2⟩
  have polynomial_rings_exists_lem_690 : 0 ≤ (Q + B₃ + 2) ^ c₄ (deriv_eq_zero_lem D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (deriv_eq_zero_lem D) = B₄ at *
  have core_arithmetic_le_lem_4402 := mul_nonneg IsPolynomialRingsExistsPred146 polynomial_rings_exists_lem_690
  have CoreArithmeticNs3418 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), CombinatoricsGraphNs186 (Y * B₄) (∏ i ∈ I, d i) := fun I => MatrixLinearNs852.mono (MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans cardDef_120) polynomial_rings_exists_lem_690)
  have li := fun j => (exp_norm_le_lem_38 _ _ _ D.X _ _ 1 1 _ s z one_pos (exp_card_abs_le_lem_2 (coeff_abs_le_lem_20 (T' j) fun i => (matrix_linear_le_lem_2088 j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => exp_card_abs_le_lem_2 (coeff_abs_le_lem_20 (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have val_fld_2500 : (0 : ℝ) ≤ deriv_eq_zero_lem D + 1 + (deriv_eq_zero_lem D + 1).factorial * ((Y + 2) ^ c₂ (deriv_eq_zero_lem D)) ^ (deriv_eq_zero_lem D + 1) := by positivity
  generalize (deriv_eq_zero_lem D + 1 + (deriv_eq_zero_lem D + 1).factorial * ((Y + 2) ^ c₂ (deriv_eq_zero_lem D)) ^ (deriv_eq_zero_lem D + 1) : ℝ) = h_step_hyp_57492 at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero h_eq_hyp_6890 (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) h_eq_hyp_630,
    MatrixLinearNs852.mono (MatrixLinearNs852.mul (MatrixLinearNs852.mul h_dvd_hyp_244 (d3 _)) h_step_hyp_23818) (by linarith), by linarith⟩, ⟨artin_galois_mem_lem_526, artin_galois_le_lem_2152, fun j => matrix_linear_le_lem_2452 (li j) (by linarith)⟩,
    matrix_linear_le_lem_2452 (exp_card_abs_le_lem_2 (witt_subspace_eq_lem_1110 h_step_hyp_49908 (MatrixLinearNs852.mul h_dvd_hyp_244 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, matrix_linear_ne_zero_lem_490, -⟩ := IsMvpolyPolyCoeffNeZeroPred y v _ 1 none (sum_mem_lem_1720 _ mvpolyPolyAbsDef_50)
  have g1 := matrixLinearDef_936 y v
  refine ⟨g1, s1, fun j => polynomial_rings_ne_zero_of_mvpoly_poly_lem_120 matrix_linear_ne_zero_lem_490 (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := AlgebraicNumbers) (inv_mem (artin_galois_exists_lem_488 h_dvd_hyp_244))⟩ : mvpolyPolyDef_32 (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y))))).mul
      (polynomial_rings_eq_lem_356 (polynomial_rings_eq_lem_3818 (polynomial_rings_eq_lem_5398 i) v.1 s1))
    have b := ((IsMvpolyPolyCoeffNeZeroPred y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h_eq_hyp_6890])).mp a)).1
    rw [pow_one] at b
    exact convex_measure_le_lem_1734 (one_mul (z y i) ▸ b :) (core_arithmetic_le_lem_4244 _ (Nat.le_add_left _ _))
  · obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := v₀.polynomial_rings_eq_lem_90 v
    have h_coeff_eq_hyp_30 : ∀ j, φ (coreArithmeticDef_2880 z A y₀ j) = coreArithmeticDef_2880 z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, h_mvpoly_poly_hyp_26 _ (artin_galois_le_lem_2152 j k)]; exact congrArg _ (h_mem_hyp_3796 (some k)))
    have a := artin_galois_le_lem_1172 (polynomial_rings_eq_lem_6654 (d2 i) φ h_mvpoly_poly_hyp_26) (MatrixLinearNs852.mul (MatrixLinearNs852.mul h_step_hyp_23818 (d3 (Finset.univ.erase i))) h_step_hyp_23818)
    rw [show φ ∘ coreArithmeticDef_1360 w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = artinGaloisDef_1592 (coreArithmeticDef_2880 z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (h_coeff_eq_hyp_30 _) (h_coeff_eq_hyp_30 _))] at a
    refine log_le_lem_776 ((congrArg (MatrixLinearNs1324 q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, h_coeff_eq_hyp_30, h_mvpoly_poly_hyp_26 _ (artin_galois_exists_lem_488 h_dvd_hyp_244), h_mvpoly_poly_hyp_26 _ (artin_galois_exists_lem_488 h_step_hyp_23818), h_mvpoly_poly_hyp_26 _ (artin_galois_exists_lem_488 (d1 i)),
      show φ (z y₀ i) = z y i from h_mem_hyp_3796 (some i), show φ (lam * _) = lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w from h_mem_hyp_3796 none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w = G, coreArithmeticDef_2880 z A y 0 = t at g1 s1
    field_simp
    ring
end PureShimura.PolynomialRingsNs1568.H.SchemesCurvesNs650
