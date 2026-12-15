import Proofs.AbelianHeights.CoreArithmeticNs1418ContainsSpecialLinear
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticEq
import Proofs.MatrixLinear.CoreArithmeticNs484SumExists6

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open MatrixLinearNs2372 Finset Matrix Complex Metric MatrixLinearNs2726.A
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
open MatrixLinearNs2372.N (IsMatrixAbsExistsPred18)
open scoped ContDiff
variable {g : ℕ}

theorem core_arithmetic_le_lem_370 (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ polynomial_rings_eq_lem_2 g ∧ (7 * g + 1 : ℝ) ^ g ≤ polynomial_rings_eq_lem_2 g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ polynomial_rings_eq_lem_2 g ∧ (16 : ℝ) ≤ polynomial_rings_eq_lem_2 g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ polynomial_rings_eq_lem_2 g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (core_arithmetic_le_lem_6802 g).1
  have h2 : 2 ^ 4 ≤ polynomial_rings_eq_lem_2 g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ polynomial_rings_eq_lem_2 g := (core_arithmetic_le_lem_6802 g).1
  have h4 : _ ≤ polynomial_rings_eq_lem_2 g := (core_arithmetic_le_lem_6802 g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem core_arithmetic_eq_lem_15258 (v : complexAnalyticDef_90 g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem abs_exists_lem_256 (v : complexAnalyticDef_90 g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [core_arithmetic_eq_lem_15258 v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [core_arithmetic_eq_lem_15258 v h.le]; exact dif_neg h.not_ge

theorem core_arithmetic_eq_lem_4174 (i j : Fin g) : ∃ p, ∀ v : complexAnalyticDef_90 g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => core_arithmetic_eq_lem_15258 v h⟩) fun h => ⟨_, fun v => (abs_exists_lem_256 v i j).trans (core_arithmetic_eq_lem_15258 v h)⟩

theorem core_arithmetic_eq_lem_3148 (t : CoreArithmeticNs2664 g → ℝ) (p : complexAnalyticDef_106 g) : (sumDef_8 t p).re = matrixDef_400 p t := by simp [sumDef_8]
theorem core_arithmetic_le_lem_826 (t : CoreArithmeticNs2664 g → ℝ) (p : complexAnalyticDef_106 g) : (sumDef_8 t p).im = absDef_186 p.1.1 p.1.2 t := by simp [sumDef_8]

theorem abs_le_lem_1964 {t : CoreArithmeticNs2664 g → ℝ} {u : complexAnalyticDef_90 g} (h1 : ∀ p, matrixDef_400 p t = (u p).re) (h2 : ∀ i j, i ≤ j → absDef_186 i j t = polynomialRingsDef_766 u i j) : sumDef_8 t = u :=
  funext fun p => Complex.ext ((core_arithmetic_eq_lem_3148 t p).trans (h1 p)) ((core_arithmetic_le_lem_826 t p).trans ((h2 _ _ p.2).trans (congrArg im (core_arithmetic_eq_lem_15258 u p.2))))

theorem abs_le_lem_706 {t : CoreArithmeticNs2664 g → ℝ} {v : complexAnalyticDef_90 g} {ρ : ℝ} (h : v ∈ closedBall (sumDef_8 t) ρ) (i j : Fin g) : |polynomialRingsDef_766 v i j - absDef_186 i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [polynomialRingsDef_766, abs_exists_lem_256, absDef_186, sum_mem_lem_1998] at this
  rw [polynomialRingsDef_766, core_arithmetic_eq_lem_15258 v l, ← core_arithmetic_le_lem_826 t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - sumDef_8 t) _).trans (mem_closedBall_iff_norm.1 h))

theorem core_arithmetic_le_lem_562 {t : CoreArithmeticNs2664 g → ℝ} {v : complexAnalyticDef_90 g} (h : v ∈ closedBall (sumDef_8 t) (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3)) :
    v ∈ ConvexMeasureNs1340 g ∧ ∀ i, mvpoly_poly_det_exists_lem_2 i t ≤ 2 * polynomialRingsDef_766 v i i := by
  obtain ⟨a, b, c, d⟩ := sum_ne_zero_of_abs_lem (Y := polynomialRingsDef_766 v) (threeSiteGhzOrWittVar t) (one_le_pow₀ (by norm_num)) (core_arithmetic_eq_lem_25148 t) (core_arithmetic_le_lem_370 g).1 (abs_le_lem_706 h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - sumDef_8 t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(core_arithmetic_le_lem_370 g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, core_arithmetic_eq_lem_3148] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (matrixDef_400 p t), show |matrixDef_400 p t| < 1 from abs_lt_lem_358 _]

theorem core_arithmetic_le_of_norm_lem {v Δ : complexAnalyticDef_90 g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : complexAnalyticDef_106 g, ‖Δ p‖ ≤ a * min (polynomialRingsDef_766 v p.1.1 p.1.1) (polynomialRingsDef_766 v p.1.2 p.1.2) ^ 2) :
    normSumDef_16 v Δ ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_le_lem_406 g)).trans ?_) a0
  have h1 := (core_arithmetic_le_lem_370 g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  push_cast
  nlinarith

theorem core_arithmetic_le_of_norm_lem_20 {v Δ : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 * normSumDef_16 v Δ ≤ 1 / 2 * a := by
  have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith [(core_arithmetic_le_lem_370 g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (core_arithmetic_le_of_norm_lem (a := a * (polynomial_rings_eq_lem_2 g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ MatrixLinearNs996.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (core_arithmetic_eq_lem_15176.1 _).le (core_arithmetic_eq_lem_15176.1 _).le))

theorem core_arithmetic_mem_lem_818 (p : complexAnalyticDef_106 g) : ContDiff ℝ ω fun t => sumDef_8 t p :=
  diff_eq_lem_128 (by simp only [core_arithmetic_eq_lem_3148]; exact submodule_abs_eq_lem_22 (matrix_linear_mem_lem_912 g).2 (matrix_linear_le_lem_2234 (submodule_mem_lem_370 (.inl p))))
    (by simp only [core_arithmetic_le_lem_826]; exact submodule_abs_eq_lem_22 (matrix_linear_mem_lem_912 g).2 (core_arithmetic_prop_lem_12 (List.subset_append_right _ (ArtinGaloisNs1838 g)) (matrix_linear_mem_lem_1608 p.1.1 p.1.2)))

theorem core_arithmetic_eq_lem_236 {ψ : complexAnalyticDef_90 g → complexAnalyticDef_90 g} {δ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g} (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ ConvexMeasureNs1340 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (CoreArithmeticNs2664 g → ℝ) → complexAnalyticDef_90 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t) ∧
      (∀ p, IsMatrixAbsExistsPred18 p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sumDef_8 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (matrixDef_400 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nu_2 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (complexAnalyticDef_42 (k + 1)) t ξ| ≤ Λ) → normSumDef_16 (T t) (fderiv ℝ T t ξ) ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := core_arithmetic_le_lem_370 g
  have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  have abelianHeightsDef_598 : 3 * (g : ℝ) + 1 ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  have e0 : 0 < 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3 = polynomial_rings_eq_lem_2 g * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by field_simp
  have e2 : (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * ((polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4)) = 1 := by field_simp
  have matrix_linear_eq_lem_6810 : ∀ v ∈ ConvexMeasureNs1340 g, AnalyticAt ℂ ψ v := fun v core_arithmetic_eq_lem_15176 => AnalyticAt.pi fun p => (hs p v core_arithmetic_eq_lem_15176).1
  have dp : ∀ v ∈ ConvexMeasureNs1340 g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 * normSumDef_16 v Δ := fun v core_arithmetic_eq_lem_15176 Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v core_arithmetic_eq_lem_15176).1.differentiableAt]
    exact (hs p v core_arithmetic_eq_lem_15176).2.2 Δ
  have hf : ∀ v ∈ ConvexMeasureNs1340 g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v core_arithmetic_eq_lem_15176 Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v core_arithmetic_eq_lem_15176 Δ p).trans (core_arithmetic_le_of_norm_lem_20 core_arithmetic_eq_lem_15176 (norm_nonneg _) (norm_le_pi_norm Δ))
  have matrix_linear_le_lem_2338 : ∀ v ∈ ConvexMeasureNs1340 g, ‖ψ v‖ ≤ 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 := fun v core_arithmetic_eq_lem_15176 => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v core_arithmetic_eq_lem_15176).2.1
  obtain ⟨τ, hτ⟩ := core_arithmetic_eq_lem_90 (R := ConvexMeasureNs1340 g) (ψ := ψ) (ρ := 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3) (by positivity) fun v core_arithmetic_eq_lem_15176 =>
    ⟨matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176, (matrix_linear_le_lem_2338 v core_arithmetic_eq_lem_15176).trans (by rw [e1]; nlinarith), hf v core_arithmetic_eq_lem_15176⟩
  replace hτ := fun t => hτ (sumDef_8 t) fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_le_lem_562 core_arithmetic_eq_lem_15176).1
  have polynomialRingsDef_692 : ContDiff ℝ ω (sumDef_8 (g := g)) := contDiff_pi.2 core_arithmetic_mem_lem_818
  have MatrixLinearNs862 := matrix_linear_eq_lem_10030 (fun t => (hτ t).1) polynomialRingsDef_692
  have ArtinGaloisNs3102 := fun t => core_arithmetic_le_lem_562 (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (sumDef_8 t)) t ξ + fderiv ℂ ψ (τ (sumDef_8 t)) (fderiv ℝ (fun t => τ (sumDef_8 t)) t ξ) =
      fun k => fderiv ℝ (fun t => sumDef_8 t k) t ξ := fun t ξ => by
    have d := MatrixLinearNs862.differentiable (by simp) t
    have c := diff_deriv_eq_lem_14 (T := fun t => τ (sumDef_8 t)) (matrix_linear_eq_lem_6810 _ (ArtinGaloisNs3102 t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => sumDef_8 t) t = _ from fderiv_pi fun p => (core_arithmetic_mem_lem_818 p).differentiable (by simp) t]
    rfl
  refine ⟨_, MatrixLinearNs862, fun t => ⟨(ArtinGaloisNs3102 t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => core_arithmetic_eq_of_norm_lem_20 (hf _ (ArtinGaloisNs3102 t).1) ?_, fun t ξ Λ h_eq_hyp_4494 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩
    have sp : sym (mvpolyPolySuppDef_10 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => core_arithmetic_eq_lem_15258 _ h) fun h =>
      (abs_exists_lem_256 _ i j).trans ((core_arithmetic_eq_lem_15258 _ h).trans (s1.apply i j))
    have u : CoreArithmeticNs466 ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have sumDef_200 : ∀ i j, polynomialRingsDef_766 (mvpolyPolySuppDef_10 p) i j = sumDef_444 ν d i j := fun i j => by
      rw [polynomialRingsDef_766, sp, ← matrix_eq_lem_1838, ← a7]; rfl
    have convexMeasureDef_642 := core_arithmetic_eq_lem_20662 u polynomial_rings_le_lem_1128 fun i j _ => sumDef_200 i j
    obtain ⟨t0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_of_abs_lem_20 (Y := polynomialRingsDef_766 (mvpolyPolySuppDef_10 p)) (η := 0) (fun q => (mvpolyPolySuppDef_10 p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 (fun i => by linarith [polynomial_rings_le_lem_1128 i]) fun i j h => by simp [convexMeasureDef_642 i j h]
    have e := abs_le_lem_1964 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
    have coreArithmeticDef_2690 : mvpolyPolySuppDef_10 p ∈ ConvexMeasureNs1340 g := (core_arithmetic_le_lem_562 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p) ∈ closedBall (sumDef_8 t0) (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact matrix_linear_le_lem_2338 _ coreArithmeticDef_2690
    have dl : ∀ i, 8 * (polynomial_rings_eq_lem_2 g * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (core_arithmetic_eq_lem_25148 t0).one i
      simp only [polynomial_rings_eq_lem_4406, convexMeasureDef_642 i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ MatrixLinearNs996
      have k : 0 < (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (polynomial_rings_le_lem_1128 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 e0.le
    obtain ⟨t, c1, -, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_of_abs_lem_20 (Y := polynomialRingsDef_766 (mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p))) (fun q => ((mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p)) q).re) (fun q => by
        have linear_recurrence_eq_lem_486 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (matrix_linear_le_lem_2338 _ coreArithmeticDef_2690))
        have linear_recurrence_eq_lem_500 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(mvpolyPolySuppDef_10 p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 dl
      fun i j h => (abs_le_lem_228 u dl (by positivity) e0.le (fun i j h => by rw [← sumDef_200, ← polynomial_rings_eq_lem_3516 i j h]; exact abs_le_lem_706 nb i j)
        (η.trans (by linarith [mul_pos MatrixLinearNs996 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ coreArithmeticDef_2690 (abs_le_lem_1964 c1 matrix_linear_eq_lem_12938).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (ArtinGaloisNs3102 t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have polynomial_rings_lt_lem_158 : ∀ Δ, 0 ≤ normSumDef_16 (τ (sumDef_8 t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (sumDef_8 t)) t ξ = Δ at k ⊢
    have linear_recurrence_eq_lem_486 := core_arithmetic_le_of_norm_lem_20 (ArtinGaloisNs3102 t).1 (mul_nonneg e0.le (polynomial_rings_lt_lem_158 Δ)) (dp _ (ArtinGaloisNs3102 t).1 Δ)
    have linear_recurrence_eq_lem_500 : normSumDef_16 (τ (sumDef_8 t)) Δ ≤ normSumDef_16 (τ (sumDef_8 t)) (Δ + fderiv ℂ ψ (τ (sumDef_8 t)) Δ) + normSumDef_16 (τ (sumDef_8 t)) (fderiv ℂ ψ (τ (sumDef_8 t)) Δ) := by
      simp only [normSumDef_16, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have linear_recurrence_eq_lem_320 := core_arithmetic_le_of_norm_lem (v := τ (sumDef_8 t)) (Δ := fun k => fderiv ℝ (fun t => sumDef_8 t k) t ξ) (a := (polynomial_rings_eq_lem_2 g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have polynomial_rings_prop_lem_664 : ∀ {f : MatrixLinearNs2726.CoreArithmeticNs2252 (CoreArithmeticNs2664 g)} {D}, f ∈ MatrixLinearNs2726.W (ConvexMeasureNs386 g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((submodule_abs_eq_lem_22 (matrix_linear_mem_lem_912 g).2 h).differentiable (by simp)) t
        refine (deriv_norm_le_of_diff_lem_2 (x := matrixDef_400 p) (polynomial_rings_prop_lem_664 (matrix_linear_le_lem_2234 (submodule_mem_lem_370 (.inl p)))) (polynomial_rings_prop_lem_664 (core_arithmetic_prop_lem_12 (List.subset_append_right _ (ArtinGaloisNs1838 g))
          (matrix_linear_mem_lem_1608 p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (deriv_abs_le_lem h2 h3 _ _)).trans ?_)
        have g1 := (core_arithmetic_eq_lem_25148 t).one p.1.1
        have m : 4 ^ g * mvpoly_poly_det_exists_lem_2 p.1.1 t ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * min (polynomialRingsDef_766 (τ (sumDef_8 t)) p.1.1 p.1.1) (polynomialRingsDef_766 (τ (sumDef_8 t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * mvpoly_poly_det_exists_lem_2 p.1.1 t ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * polynomialRingsDef_766 (τ (sumDef_8 t)) j j := fun j hj => by
            have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left ((core_arithmetic_eq_lem_25148 t).le _ j hj) (zero_le_one.trans c1)
            have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left ((ArtinGaloisNs3102 t).2 j) (sq_nonneg (polynomial_rings_eq_lem_2 g : ℝ))
            have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 by nlinarith) ((core_arithmetic_eq_lem_25148 t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * mvpoly_poly_det_exists_lem_2 p.1.1 t = A at g1 m ⊢
        generalize min (polynomialRingsDef_766 (τ (sumDef_8 t)) p.1.1 p.1.1) (polynomialRingsDef_766 (τ (sumDef_8 t)) p.1.2 p.1.2) = y at m ⊢
        have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) h_eq_hyp_4494
        have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) h_eq_hyp_4494
        have matrix_linear_ne_zero_lem_334 := mul_le_mul abelianHeightsDef_598 core_arithmetic_exists_lem_182 (by positivity) MatrixLinearNs996.le
        linarith
    rw [k] at linear_recurrence_eq_lem_500
    rw [mul_left_comm] at linear_recurrence_eq_lem_486
    linarith [le_of_mul_le_mul_left linear_recurrence_eq_lem_486 e0]

end CoreArithmeticNs1418.CoreArithmeticNs484
