import Proofs.ComplexAnalytic.ComplexAnalyticAnalysisNAnalysisComplexAnalyticEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticAnalysisNs
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure ConvexMeasureNs1988 (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  core_arithmetic_eq_lem_19028 : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  suppCoeffSumDef_2 : ∀ (w : E) (a b : ι), ∃ Q, IsForm 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def ConvexMeasureNs58 {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, IsForm k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def cone_2 (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem ConvexMeasureNs1988.polynomial_rings_exists_lem_8 {φ : E → ι → ℂ} (h : ConvexMeasureNs1988 φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.core_arithmetic_eq_lem_19028 z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem ConvexMeasureNs1988.convex_measure_eq_lem_10 {φ : E → ι → ℂ} (h : ConvexMeasureNs1988 φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem ConvexMeasureNs1988.inj_prop_lem_34 {φ : E → ι → ℂ} (h : ConvexMeasureNs1988 φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (cone_2 φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using core_arithmetic_eq_lem_15176
  obtain ⟨e1, e2⟩ := h.core_arithmetic_eq_lem_19028 _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem polynomial_rings_eq_lem_6126 {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : ConvexMeasureNs1988 φ) (h' : ConvexMeasureNs1988 φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : ConvexMeasureNs58 φ p K) (hd' : ConvexMeasureNs58 φ' p' K)
    (coreArithmeticDef_1500 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), cone_2 φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, h_le_hyp_11480, hi₁⟩ := h.inj_prop_lem_34 (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := complex_analytic_eq_of_inj_lem_6 hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have h_mem_hyp_204 : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := diff_eventually_of_finrank_inj_lem (t.hasStrictFDerivAt.comp (1, 0) h_le_hyp_11480)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, h_step_hyp_38258⟩ := hrel (W i)
    refine mvpoly_poly_deriv_exists_lem_20 (fun z => W i (φ z)) (fun l P hP h0 core_arithmetic_eq_lem_15176 => ?_) k F hF0 hF h_step_hyp_38258
    refine complex_analytic_eq_zero_of_mvpoly_poly_lem_26 h0 (hr₁.mono fun u hu => ⟨W i (cone_2 φ (r₁ u)), hu, ?_⟩)
    rw [cone_2, map_smul, complex_analytic_eq_of_mvpoly_poly_lem_38 hP, core_arithmetic_eq_lem_15176, mul_zero]
  choose l Q hl hQ h_eq_hyp_7032 h_nat_deg_hyp_20 using artin_galois_exists_of_submodule_matrix_lem
  have sumDef_264 : IsForm (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    IsForm.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun i => complex_analytic_eq_of_mvpoly_poly_lem_26 (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := prod_exists_of_diff_lem Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (mvpoly_poly_eq_lem_712 (pderiv none (Q i))).comp ((W i).differentiable.comp h.convex_measure_eq_lem_10)
      exact this) h_nat_deg_hyp_20
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ sumDef_264 hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have h_step_hyp_17002 : ∀ i (q : ℂ × E), eval (W i (cone_2 φ' q)) (Q i) = 0 := by
    intro i q
    have hf := complex_analytic_eq_of_mvpoly_poly_lem_26 (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, sum_eq_lem_1098⟩ := coreArithmeticDef_1500 c
      have h1 := h_eq_hyp_7032 i (p c)
      rw [sum_eq_lem_1098, map_smul, complex_analytic_eq_of_mvpoly_poly_lem_38 (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [cone_2, map_smul, complex_analytic_eq_of_mvpoly_poly_lem_38 (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, sum_eq_lem_1098⟩ := coreArithmeticDef_1500 a
  have hx : cone_2 φ' (s, p' a) = φ (p a) := sum_eq_lem_1098.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((mvpolyPolyContDef (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (complex_analytic_eq_of_mvpoly_poly_lem_4 (Q i) _).comp _ (W i).hasStrictFDerivAt
  have det_exists_lem_30 : ∀ v, t v = 0 → (∀ i, mvpolyPolyContDef (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v core_arithmetic_eq_lem_15176 hq
    ext i
    have := hq i
    rw [mvpoly_poly_deriv_eq_lem_168, Fintype.sum_option] at this
    simp only [hWs, core_arithmetic_eq_lem_15176, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h_mem_hyp_204] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := complex_analytic_exists_of_inj_lem hΨ ((injective_iff_map_eq_zero _).2 fun v core_arithmetic_eq_lem_15176 =>
    det_exists_lem_30 v (congrArg Prod.fst core_arithmetic_eq_lem_15176) fun i => congrFun (congrArg Prod.snd core_arithmetic_eq_lem_15176) i)
  obtain ⟨D', hD', hi'⟩ := h'.inj_prop_lem_34 (s, p' a) hs
  have h_inj_hyp_128 : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v core_arithmetic_eq_lem_15176 => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (det_exists_lem_30 _ core_arithmetic_eq_lem_15176 fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((mvpolyPolyContDef (Q i) (W i (φ (p a)))).comp (W i))
        (cone_2 φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ cone_2 φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact h_step_hyp_17002 i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := diff_eventually_of_finrank_inj_lem (t.hasStrictFDerivAt.comp (s, p' a) hD') h_inj_hyp_128 hdim
  simp only [hx] at hr hr0 hrd
  have h_diff_hyp_42 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.convex_measure_eq_lem_10 _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) h_diff_hyp_42
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.convex_measure_eq_lem_10 _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), cone_2 φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (cone_2 φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, h_diff_hyp_42.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (h_step_hyp_17002 i _).trans (h_eq_hyp_7032 i z).symm

theorem polynomial_rings_exists_of_mvpoly_poly_lem_52 {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : ConvexMeasureNs1988 φ) (h' : ConvexMeasureNs1988 φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (h_norm_lt_hyp_22 : 16 ≤ K) (hd : ConvexMeasureNs58 φ p K) (hd' : ConvexMeasureNs58 φ' p' K)
    (coreArithmeticDef_1500 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, h_ne_zero_hyp_1598, h_diff_on_diff_hyp_28, hψ⟩ := mvpoly_poly_exists_of_ideal_prime_lem_4 h h' hdim hrel hk hK hd hd' coreArithmeticDef_1500
  obtain ⟨b₀, hb₀⟩ := h.polynomial_rings_exists_lem_8 ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.polynomial_rings_exists_lem_8 ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.polynomial_rings_exists_lem_8 (p' a)
  choose Q hQ coreArithmeticDef_482 using fun i => h.suppCoeffSumDef_2 (p a) i b₀
  choose Q' hQ' h_eq_hyp_2390 using fun i => h'.suppCoeffSumDef_2 (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 h_norm_lt_hyp_22 _ (((hQ' i).mul (hQ j)).core_arithmetic_prop_lem_12 ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, norm_sum_le_lem_4⟩ := coreArithmeticDef_1500 c
    obtain ⟨r, -, coreArithmeticDef_1504⟩ := coreArithmeticDef_1500 (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at coreArithmeticDef_1504
    have hi := coreArithmeticDef_482 i (p c)
    have hj := coreArithmeticDef_482 j (p c)
    rw [norm_sum_le_lem_4, (hQ i).complex_analytic_eq_lem_742, coreArithmeticDef_1504] at hi
    rw [norm_sum_le_lem_4, (hQ j).complex_analytic_eq_lem_742, coreArithmeticDef_1504] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← h_eq_hyp_2390 i, ← h_eq_hyp_2390 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.convex_measure_eq_lem_10.continuous
  have hc' := h'.convex_measure_eq_lem_10.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [h_ne_zero_hyp_1598] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := h_ne_zero_hyp_1598 ▸ h_diff_on_diff_hyp_28.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have matrixDef_316 : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [matrixDef_316] using this.tendsto (p a)
  have matrix_linear_le_lem_2088 : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [matrixDef_316] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have matrix_linear_lt_lem_352 : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp matrix_linear_le_lem_2088
  have matrix_linear_eq_lem_12402 : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div matrix_linear_lt_lem_352 ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.inj_prop_lem_34 (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := complex_analytic_exists_of_inj_lem hD' hi'
  have h_step_hyp_4156 : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, matrix_linear_lt_lem_352.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (matrix_linear_eq_lem_12402.prodMk_nhds matrix_linear_le_lem_2088).eventually hU] with z e1 e2 m0 m1 log_sum_prod_exists_lem u1 core_arithmetic_eq_lem_20322
    refine congrArg Prod.snd (hinj u1 core_arithmetic_eq_lem_20322 (e2.trans (polynomial_rings_eq_lem_6126 log_sum_prod_exists_lem fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← h_eq_hyp_2390 a₁, ← h_eq_hyp_2390 j] at g
    have hi := coreArithmeticDef_482 a₁ z
    have hj := coreArithmeticDef_482 j z
    rw [← e1, cone_2, (hQ _).complex_analytic_eq_lem_742] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have core_arithmetic_exists_lem_828 : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have matrixLinearDef_1242 := complex_analytic_eventually_lem_32 core_arithmetic_exists_lem_828.hasFDerivAt (by simp [h_ne_zero_hyp_1598]) ((tr.eventually h_step_hyp_4156).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.convex_measure_eq_lem_10
    have d2 := h'.convex_measure_eq_lem_10
    refine complex_analytic_eq_zero_of_diff_lem_2 (a := 0) (by fun_prop) ?_
    filter_upwards [matrixLinearDef_1242, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, cone_2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.polynomial_rings_exists_lem_8 z
  obtain ⟨j, hj⟩ := h'.polynomial_rings_exists_lem_8 (R z + (p' a - R (p a)))
  have matrix_linear_eq_lem_7668 : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine polynomial_rings_eq_lem_6126 hi fun c => ?_
    have := artin_galois_exists_of_submodule_matrix_lem i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, matrix_linear_eq_lem_7668⟩
  rw [matrix_linear_eq_lem_7668, h0, zero_smul, Pi.zero_apply]

end MatrixLinearNs2372.ComplexAnalyticAnalysisNs
