import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Matrix

theorem has_deriv_eq_of_mvpoly_poly_lem_6 {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem mvpoly_poly_eq_lem_864 {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem has_deriv_sum_eq_lem_4 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, wittSubspaceDef_304 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * matrixSumMatrixDef_26 Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := abs_sum_le_of_matrix_lem_2 h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a + 2 * a.1 i * s))
    (diff_eq_lem_22.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => wittSubspaceDef_304 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    has_deriv_eq_lem_74 (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (exp_abs_sum_eq_lem_6 (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖matrixDef_640 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖matrixDef_640 Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a + 2 * a.1 i * s) *
        wittSubspaceDef_304 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (matrixDef_640 Ω a + Pi.single i s))) := by
      rw [hf, ← matrix_linear_eq_lem_13108]
      simp only [core_arithmetic_eq_lem_7336 h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (norm_prod_le_of_mvpoly_poly_lem (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, matrixSumMatrixDef_26,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem log_eventually_lem_42 (h : ComplexAnalyticNs12 Ω) (N : ℕ) (a : MatrixStruct42 ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → MatrixStruct42 ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * core_arithmetic_nonempty_lem N Ω (γ s) b) (κ * matrixDef_10 N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => wittSubspaceDef_304 (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [matrix_linear_ne_zero_lem_794], by simp, fun b => ?_⟩
  have d := has_deriv_sum_eq_lem_4 h (a + matrixDef_680 b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) a)) using 1
  · funext s
    have e : matrixDef_856 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [matrixDef_856, Pi.single_apply]
      split_ifs <;> simp
    simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, matrixSumMatrixDef_26, Option.elim, one_mul, ← tsum_mul_left,
      ← matrix_linear_eq_lem_13108]
    refine tsum_congr fun l => congrArg wittSubspaceDef_304 ?_
    simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, add_zero, matrix_linear_eq_lem_12696, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [matrixDef_10, of_apply]
    ring

theorem witt_subspace_ne_zero_lem_184 : IsMvpolyPolyMatrixNeZeroPred10 := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, inf_place_fld_8, c₀, γ₀, d⟩ := log_eventually_lem_42 h N a j
  have e := has_deriv_eq_of_mvpoly_poly_lem_6 (x := fun s => c s • core_arithmetic_nonempty_lem N Ω (γ s)) d Q
  simp only [mvpoly_poly_eq_lem_864 hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ inf_place_fld_8 ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Height

theorem log_height_eq_lem_36 {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem matrix_exists_lem_98 (n : ℤ) (t : ℂ) : wittSubspaceDef_304 (n * t) = wittSubspaceDef_304 t ^ n := by
  rw [wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_int_mul, mul_left_comm]

theorem abelian_heights_exists_of_matrix_lem {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : ComplexAnalyticNs12 Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : CoreArithmeticStruct10 ν N) :
    ∃ (n : ℤ) (r : CoreArithmeticStruct10 ν M),
      core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) b = wittSubspaceDef_304 (1 / M ^ 2) ^ n * matrixMatrixDef_44 M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, matrixDef_680 b = (M : ℝ)⁻¹ • wittSubspaceDef_170 u :=
    ⟨(j : ℤ) • coreArithmeticDef_2590 b, by
    rw [core_arithmetic_eq_lem_22874, core_arithmetic_eq_zero_lem_986, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 M l + matrixDef_680 b = matrixDef_680 r + wittSubspaceDef_170 q := by
    rw [core_arithmetic_eq_lem_118, hu, ← smul_add, ← core_arithmetic_lt_lem_298, hq, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← core_arithmetic_eq_lem_22874]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (coreArithmeticDef_2590 r).2 - q.2 ⬝ᵥ
    (coreArithmeticDef_2590 r).1), r, ?_⟩
  rw [witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48, e, complex_analytic_eq_lem_534 h,
    ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_exists_lem_98, matrixMatrixDef_44]
  congr 2
  rw [hu, core_arithmetic_eq_lem_22874 r, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_12668,
    core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_21946, core_arithmetic_eq_lem_18276,
    core_arithmetic_eq_lem_18276]
  push_cast
  field_simp
  ring

theorem abelian_heights_eq_lem_2260 : IsLogHeightExistsPred := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  choose n r hr using abelian_heights_exists_of_matrix_lem z.absDef_314 M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← matrix_exists_lem_98, core_arithmetic_eq_lem_5658 (t := 0) 1 (by
      push_cast; field_simp; ring),
      matrix_linear_ne_zero_lem_794])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, inf_place_fld_8, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_eq_lem_36 fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end CoreArithmeticNs2522

end
