import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticExists

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open MatrixLinearNs2372 Finset Matrix Complex Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
open scoped ContDiff
variable {g : ℕ}

def IsMatrixAbsExistsPred8 (τ : ArtinGaloisNs1088 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : complexAnalyticDef_90 g → complexAnalyticDef_90 g} {T : (CoreArithmeticNs2664 g → ℝ) → complexAnalyticDef_90 g}

theorem deriv_norm_le_lem_20 (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v core_arithmetic_eq_lem_15176).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v core_arithmetic_eq_lem_15176).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v core_arithmetic_eq_lem_15176).1.differentiableAt]
      exact ((hs p v core_arithmetic_eq_lem_15176).2.2 Δ).trans (core_arithmetic_le_of_norm_lem_20 core_arithmetic_eq_lem_15176 (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem core_arithmetic_eq_lem_5766 (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p) {t : CoreArithmeticNs2664 g → ℝ} {u v : complexAnalyticDef_90 g} (hu : u ∈ ConvexMeasureNs1340 g)
    (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) (h1 : u + ψ u = sumDef_8 t) (h2 : v + ψ v = sumDef_8 t) : u = v := by
  have polynomial_rings_le_lem_1608 := (core_arithmetic_le_lem_370 g).2.2.2
  have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith
  have e0 : 0 < 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3 = polynomial_rings_eq_lem_2 g * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := core_arithmetic_eq_lem_90 (R := ConvexMeasureNs1340 g) (ψ := ψ) (ρ := 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 3) (by positivity) fun v core_arithmetic_eq_lem_15176 =>
    ⟨(deriv_norm_le_lem_20 hs core_arithmetic_eq_lem_15176).1, (deriv_norm_le_lem_20 hs core_arithmetic_eq_lem_15176).2.1.trans (by rw [e1]; nlinarith), (deriv_norm_le_lem_20 hs core_arithmetic_eq_lem_15176).2.2⟩
  have k := (hτ (sumDef_8 t) fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_le_lem_562 core_arithmetic_eq_lem_15176).1).2.2.2
  exact (k u hu h1).symm.trans (k v core_arithmetic_eq_lem_15176 h2)

theorem core_arithmetic_exists_lem_1270 (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p)
    (ArtinGaloisNs3102 : ∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t) {p : ArtinGaloisNs1088 g} (hp : IsMatrixAbsExistsPred8 p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := core_arithmetic_le_lem_370 g
  have MatrixLinearNs996 : (0 : ℝ) < polynomial_rings_eq_lem_2 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ polynomial_rings_eq_lem_2 g := by nlinarith
  have e0 : 0 < 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 := by positivity
  have e2 : (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * ((polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := hp
  have sp : sym (mvpolyPolySuppDef_10 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => core_arithmetic_eq_lem_15258 _ h) fun h =>
    (abs_exists_lem_256 _ i j).trans ((core_arithmetic_eq_lem_15258 _ h).trans (s1.apply i j))
  have u : CoreArithmeticNs466 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have sumDef_200 : ∀ i j, polynomialRingsDef_766 (mvpolyPolySuppDef_10 p) i j = sumDef_444 ν d i j := fun i j => by
    rw [polynomialRingsDef_766, sp, ← matrix_eq_lem_1838, ← a7]; rfl
  have convexMeasureDef_642 := core_arithmetic_eq_lem_20662 u polynomial_rings_le_lem_1128 fun i j _ => sumDef_200 i j
  obtain ⟨t0, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_exists_of_abs_lem_2 (Y := polynomialRingsDef_766 (mvpolyPolySuppDef_10 p)) (η := 0) (fun q => (mvpolyPolySuppDef_10 p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 (fun i => by linarith [polynomial_rings_le_lem_1128 i]) fun i j h => by simp [convexMeasureDef_642 i j h]
  have e := abs_le_lem_1964 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516
  have coreArithmeticDef_2690 : mvpolyPolySuppDef_10 p ∈ ConvexMeasureNs1340 g := (core_arithmetic_le_lem_562 (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have matrix_linear_le_lem_2338 := (deriv_norm_le_lem_20 hs coreArithmeticDef_2690).2.1
  have nb : mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p) ∈ closedBall (sumDef_8 t0) (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact matrix_linear_le_lem_2338
  have dl : ∀ i, 16 * (polynomial_rings_eq_lem_2 g * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (core_arithmetic_eq_lem_25148 t0).one i
    simp only [polynomial_rings_eq_lem_4406, convexMeasureDef_642 i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ MatrixLinearNs996
    have k : 0 < (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 * (1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (polynomial_rings_le_lem_1128 i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 e0.le
  obtain ⟨t, c1, -, matrix_linear_eq_lem_12938⟩ := core_arithmetic_exists_of_abs_lem_2 (Y := polynomialRingsDef_766 (mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p))) (fun q => ((mvpolyPolySuppDef_10 p + ψ (mvpolyPolySuppDef_10 p)) q).re) (fun q => by
      have linear_recurrence_eq_lem_486 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans matrix_linear_le_lem_2338)
      have linear_recurrence_eq_lem_500 : 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(mvpolyPolySuppDef_10 p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 dl
    fun i j h => (abs_le_lem_228 u dl (by positivity) e0.le (fun i j h => by rw [← sumDef_200, ← polynomial_rings_eq_lem_3516 i j h]; exact abs_le_lem_706 nb i j)
      (η.trans (by linarith [mul_pos MatrixLinearNs996 e0])) i j h).trans η
  exact ⟨t, (congrArg sym (core_arithmetic_eq_lem_5766 hs (ArtinGaloisNs3102 t).1 coreArithmeticDef_2690 (ArtinGaloisNs3102 t).2 (abs_le_lem_1964 c1 matrix_linear_eq_lem_12938).symm)).trans sp⟩

theorem deriv_inj_prop_lem (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p) (MatrixLinearNs862 : ContDiff ℝ ω T)
    (ArtinGaloisNs3102 : ∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t) (t : CoreArithmeticNs2664 g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => core_arithmetic_eq_zero_of_has_deriv_lem_4 (t := t) fun p => ?_
  have d := MatrixLinearNs862.differentiable (by simp) t
  have c := diff_deriv_eq_lem_14 (deriv_norm_le_lem_20 hs (ArtinGaloisNs3102 t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (ArtinGaloisNs3102 t).2] at k
  exact hasDerivAt_pi.1 k p

theorem matrix_linear_prop_of_matrix_det_lem_96 {δ : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g} (hs : ∀ p, WittSubspaceNs282 (fun _ => 1 / (polynomial_rings_eq_lem_2 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ ConvexMeasureNs1340 g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (CoreArithmeticNs2664 g → ℝ) → complexAnalyticDef_90 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ ConvexMeasureNs1340 g ∧ T t + ψ (T t) = sumDef_8 t) ∧
      (∀ p, IsMatrixAbsExistsPred8 p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sumDef_8 t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (matrixDef_400 p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nu_2 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (complexAnalyticDef_42 (k + 1)) t ξ| ≤ Λ) → normSumDef_16 (T t) (fderiv ℝ T t ξ) ≤ (polynomial_rings_eq_lem_2 g : ℝ) ^ 7 * Λ :=
  let ⟨T, MatrixLinearNs862, ArtinGaloisNs3102, _, MatrixLinearNs2504, MatrixLinearNs1736⟩ := core_arithmetic_eq_lem_236 hs hd
  ⟨T, MatrixLinearNs862, ArtinGaloisNs3102, fun _ => core_arithmetic_exists_lem_1270 hs ArtinGaloisNs3102, deriv_inj_prop_lem hs MatrixLinearNs862 ArtinGaloisNs3102, MatrixLinearNs2504, MatrixLinearNs1736⟩

end CoreArithmeticNs1418.CoreArithmeticNs484
