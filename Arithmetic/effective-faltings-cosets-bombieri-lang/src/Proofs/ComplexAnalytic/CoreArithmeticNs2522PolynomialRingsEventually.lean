import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12Part2

section

open ExplicitBounds.ConvexMeasureNs1662
namespace CoreArithmeticNs2522

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem polynomial_rings_eventually_of_deriv_lem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {Φ : E → F} {e : E}
    (hΦ : AnalyticAt ℂ Φ e) (hinj : ∀ v, fderiv ℂ Φ e v = 0 → v = 0) :
    ∃ r : F → E, AnalyticAt ℂ r (Φ e) ∧ ∀ᶠ y in 𝓝 e, r (Φ y) = y := by
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ Φ e : E →ₗ[ℂ] F)
    (LinearMap.ker_eq_bot'.2 hinj)
  let L' : F →L[ℂ] E := LinearMap.toContinuousLinearMap L
  have hA : AnalyticAt ℂ (L' ∘ Φ) e := (L'.analyticAt _).comp hΦ
  have hD : HasStrictFDerivAt (L' ∘ Φ) ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E)
    e := by
    refine (L'.hasStrictFDerivAt.comp e hΦ.hasStrictFDerivAt).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hL v
  have hS := (hD.toOpenPartialHomeomorph _).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source
    hA
    hD.hasFDerivAt.fderiv
  exact ⟨(hD.toOpenPartialHomeomorph _).symm ∘ L', AnalyticAt.comp hS (L'.analyticAt _),
    hD.eventually_left_inverse⟩

private theorem ComplexAnalyticNs28.compact_norm_exists_lem_2 (h : ComplexAnalyticNs28 f Λ) (R : ℝ) :
    ∃ T : Set (ℂ × (Fin g → ℂ)), IsCompact T ∧
    ∀ x, ‖x‖ < R → (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ T, y.1 • f y.2 = x := by
  obtain ⟨K, hK, h_le_hyp_94⟩ := h.compact
  obtain ⟨m, hm, h_nat_deg_hyp_70⟩ := hK.exists_forall_le' h.differentiable.continuous.norm.continuousOn
    fun z _ => norm_pos_iff.2 (h.ne_zero z)
  refine ⟨Metric.closedBall 0 (R / m) ×ˢ K, (isCompact_closedBall _ _).prod hK, ?_⟩
  rintro _ hx ⟨z, a, rfl⟩
  obtain ⟨w, hw, hzw⟩ := h_le_hyp_94 z
  obtain ⟨c, hc⟩ := (h.fibre z w).2 hzw
  rw [hc, smul_smul] at hx ⊢
  refine ⟨(a * c, w), ⟨?_, hw⟩, rfl⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left (h_nat_deg_hyp_70 w hw) (norm_nonneg _)).trans
    ((norm_smul _ _).ge.trans hx.le)

omit [Fintype ι] in
private theorem ComplexAnalyticNs28.convex_measure_eq_zero_of_cont_lem (h : ComplexAnalyticNs28 f Λ) :
    Continuous fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2 :=
  continuous_fst.smul (h.differentiable.continuous.comp continuous_snd)

omit [Fintype ι] in
private theorem ComplexAnalyticNs28.polynomial_rings_eventually_lem_56 (h : ComplexAnalyticNs28 f Λ) {w z : Fin g → ℂ} {c a : ℂ} (hc : c ≠ 0)
    (hz : a • f z = c • f w) {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ y in 𝓝 (a, z), ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2 := by
  have ha : a ≠ 0 := fun e => smul_ne_zero hc (h.ne_zero w) (by rw [← hz, e, zero_smul])
  have hΛ : z - w ∈ Λ := (h.fibre z w).1 ⟨a⁻¹ * c, by rw [mul_smul, ← hz, inv_smul_smul₀ ha]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero w)
  have matrix_linear_eq_zero_lem_1390 : f w i ≠ 0 := hi
  have hf : Continuous fun u => f u i := (continuous_apply i).comp h.differentiable.continuous
  have hshift : Continuous fun y : ℂ × (Fin g → ℂ) => y.2 - (z - w) :=
    continuous_snd.sub continuous_const
  have hden : f (z - (z - w)) i ≠ 0 := by rwa [sub_sub_cancel]
  have hcd : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => f (y.2 - (z - w)) i) (a, z) :=
    (hf.comp hshift).continuousAt
  have hθ : ContinuousAt (fun y : ℂ × (Fin g → ℂ) => (y.1 * f y.2 i / f (y.2 - (z - w)) i,
    y.2 - (z - w))) (a, z) :=
    ((continuous_fst.mul (hf.comp continuous_snd)).continuousAt.div hcd hden).prodMk
      hshift.continuousAt
  have zmodDef_48 : (a * f z i / f (z - (z - w)) i, z - (z - w)) = (c, w) := by
    have := congrFun hz i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_sub_cancel, this, mul_div_cancel_right₀ _ matrix_linear_eq_zero_lem_1390]
  filter_upwards [hθ.preimage_mem_nhds (show N ∈ 𝓝 (_, _) by
    rwa [zmodDef_48]), hcd.eventually_ne hden] with y hy hy1
  refine ⟨_, hy, ?_⟩
  obtain ⟨b, hb⟩ := (h.fibre y.2 (y.2 - (z - w))).2 (by rwa [sub_sub_cancel])
  have matrix_linear_eq_lem_7622 : f y.2 i = b * f (y.2 - (z - w)) i := congrFun hb i
  dsimp only
  rw [matrix_linear_eq_lem_7622, ← mul_assoc, mul_div_cancel_right₀ _ hy1, mul_smul, ← hb]

private theorem ComplexAnalyticNs28.polynomial_rings_eventually_lem_30 (h : ComplexAnalyticNs28 f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0)
    {N : Set (ℂ × (Fin g → ℂ))} (hN : N ∈ 𝓝 (c, w)) :
    ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → ∃ y ∈ N, y.1 • f y.2 = x := by
  obtain ⟨T, hT, h_step_hyp_20156⟩ := h.compact_norm_exists_lem_2 (‖c • f w‖ + 1)
  let V := interior {y : ℂ × (Fin g → ℂ) | ∃ y' ∈ N, y'.1 • f y'.2 = y.1 • f y.2}
  have polynomial_rings_eq_lem_148 := ((hT.diff (isOpen_interior : IsOpen V)).image h.convex_measure_eq_zero_of_cont_lem).isClosed
  have hx0 : c • f w ∉ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) '' (T \ V) := by
    rintro ⟨y, hy, e⟩
    exact hy.2 (mem_interior_iff_mem_nhds.2 (h.polynomial_rings_eventually_lem_56 hc e hN))
  filter_upwards [polynomial_rings_eq_lem_148.isOpen_compl.mem_nhds hx0,
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖c • f w‖)] with x hx
      hR hcone
  obtain ⟨y, hy, rfl⟩ := h_step_hyp_20156 x hR hcone
  have hV : y ∈ V := not_not.1 fun hV => hx ⟨y, ⟨hy, hV⟩, rfl⟩
  have := interior_subset hV
  exact this

theorem ComplexAnalyticNs28.convex_measure_exists_lem_112 (h : ComplexAnalyticNs28 f Λ) (w : Fin g → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ (p : (ι → ℂ) → Fin g → ℂ) (q : (ι → ℂ) → ℂ), AnalyticAt ℂ p (c • f w) ∧
      AnalyticAt ℂ q (c • f w) ∧
      p (c • f w) = w ∧ ∀ᶠ x in 𝓝 (c • f w), (∃ z, ∃ a : ℂ, x = a • f z) → x = q x • f (p x) := by
  have hf : AnalyticAt ℂ f w :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ h.differentiable.differentiableOn w
      (Set.mem_univ w)
  have hD := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, w))).smul
    ((h.differentiable w).hasFDerivAt.comp (c, w) hasFDerivAt_snd)
  obtain ⟨r, hr, h_sum_eq_hyp_28⟩ :=
    polynomial_rings_eventually_of_deriv_lem (Φ := fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (e := (c, w))
    (analyticAt_fst.smul (AnalyticAt.comp hf analyticAt_snd)) (by
      rintro ⟨a, t⟩ core_arithmetic_eq_lem_15176
      rw [show fderiv ℂ (fun y : ℂ × (Fin g → ℂ) => y.1 • f y.2) (c, w) = _ from hD.fderiv] at core_arithmetic_eq_lem_15176
      have hrel : c • fderiv ℂ f w t + a • f w = 0 := by simpa using core_arithmetic_eq_lem_15176
      have ht : t = 0 := h.deriv_eq_zero_fld w t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hrel, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero w] using hrel
      rw [ha, ht, Prod.mk_zero_zero])
  refine ⟨fun x => (r x).2, fun x => (r x).1, analyticAt_snd.comp hr, analyticAt_fst.comp hr,
    congrArg Prod.snd h_sum_eq_hyp_28.self_of_nhds, ?_⟩
  filter_upwards [h.polynomial_rings_eventually_lem_30 w hc h_sum_eq_hyp_28] with x hx hcone
  obtain ⟨y, hy, rfl⟩ := hx hcone
  rw [show r (y.1 • f y.2) = y from hy]

theorem ComplexAnalyticNs28.closed_abs_exists_lem_6 (h : ComplexAnalyticNs28 f Λ) : IsClosed {x | ∃ z, ∃ a : ℂ, x = a • f z} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨T, hT, h_step_hyp_20156⟩ := h.compact_norm_exists_lem_2 (‖x‖ + 1)
  obtain ⟨y, -, rfl⟩ :=
    closure_minimal (fun u hu => h_step_hyp_20156 u hu.1 hu.2) (hT.image h.convex_measure_eq_zero_of_cont_lem).isClosed
    ((isOpen_lt continuous_norm continuous_const).inter_closure ⟨lt_add_one ‖x‖, hx⟩)
  exact ⟨y.2, y.1, rfl⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.ConvexMeasureNs1662
namespace CoreArithmeticNs2522

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem ComplexAnalyticNs28.core_arithmetic_le_lem_4 (h : ComplexAnalyticNs28 f Λ) (z : Fin g → ℂ) : AnalyticAt ℂ f z :=
  analytic_prop_of_diff_on_diff_lem isOpen_univ h.differentiable.differentiableOn z trivial

omit [Fintype ι] in
private theorem ComplexAnalyticNs28.polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 (h : ComplexAnalyticNs28 f Λ) {z : Fin g → ℂ} {a : ℂ} {x : ι →
    ℂ} (e : f z = a • x) :
    a ≠ 0 := fun o => h.ne_zero z (by rw [e, o, zero_smul])

theorem ComplexAnalyticNs28.abs_mem_lem_404 (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ') {w : Fin g → ℂ}
    (k : ∀ᶠ z in 𝓝 w, ∃ z', ∃ a : ℂ, f z = a • f' z') (z : Fin g → ℂ) :
      ∃ z', ∃ a : ℂ, f z = a • f' z' := by
  set S : Set (Fin g → ℂ) := {z | ∃ z', ∃ a : ℂ, f z = a • f' z'}
  have hS : IsClosed S := h'.closed_abs_exists_lem_6.preimage h.differentiable.continuous
  have hc : IsClosed (interior S) := by
    refine isClosed_of_closure_subset fun u hu => ?_
    obtain ⟨u', c, e⟩ := closure_minimal interior_subset hS hu
    obtain ⟨p, q, ap, artin_galois_le_lem_2152, -, hx⟩ := h'.convex_measure_exists_lem_112 u' (h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 e)
    rw [← e] at ap artin_galois_le_lem_2152 hx
    have polynomial_rings_le_lem_80 : AnalyticAt ℂ (fun z => f z - q (f z) • f' (p (f z))) u :=
      (h.core_arithmetic_le_lem_4 u).sub ((artin_galois_le_lem_2152.comp (h.core_arithmetic_le_lem_4 u)).smul ((h'.core_arithmetic_le_lem_4 _).comp
        (ap.comp (h.core_arithmetic_le_lem_4 u))))
    obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
      (polynomial_rings_le_lem_80.eventually_analyticAt.and ((h.core_arithmetic_le_lem_4 u).continuousAt.eventually hx))
    obtain ⟨v, core_arithmetic_eq_lem_15176, hv'⟩ := mem_closure_iff.1 hu _ Metric.isOpen_ball (Metric.mem_ball_self r₀)
    have z₀ := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun y hy =>
      (hr y hy).1)
      (convex_ball u r).isPreconnected core_arithmetic_eq_lem_15176 (by
        filter_upwards [mem_interior_iff_mem_nhds.1 hv',
          Metric.isOpen_ball.mem_nhds core_arithmetic_eq_lem_15176] with y y₁ y₂
        exact sub_eq_zero.2 ((hr y y₂).2 y₁))
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Metric.ball_mem_nhds u r₀] with y hy
    exact ⟨_, _, sub_eq_zero.1 (z₀ hy)⟩
  have hu := IsClopen.eq_univ ⟨hc, isOpen_interior⟩ ⟨w, mem_interior_iff_mem_nhds.2 k⟩
  exact interior_subset (s := S) (hu ▸ Set.mem_univ z)

theorem ComplexAnalyticNs28.complex_analytic_eventually_lem (h : ComplexAnalyticNs28 f Λ) : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let π : (ι → ℂ) →L[ℂ] ι → ℂ :=
    f 0 j • ContinuousLinearMap.id ℂ _ - (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).smulRight
      (f 0)
  have hπ : ∀ x, π x = f 0 j • x - x j • f 0 := fun x => rfl
  have d := π.hasFDerivAt.comp 0 (h.differentiable 0).hasFDerivAt
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith (π.comp (fderiv ℂ f 0)).toLinearMap
    (LinearMap.ker_eq_bot'.2 fun t ht => h.deriv_eq_zero_fld 0 t ((f 0 j)⁻¹ * fderiv ℂ f 0 t j) (by
      have e : f 0 j • fderiv ℂ f 0 t = fderiv ℂ f 0 t j • f 0 := sub_eq_zero.1 ht
      rw [mul_smul, ← e, inv_smul_smul₀ hj]))
  filter_upwards [eventually_nhdsWithin_iff.1 (d.eventually_ne (c := 0) ⟨C, hC⟩)] with v core_arithmetic_eq_lem_15176 m
  by_contra o
  obtain ⟨c, e⟩ := (h.fibre v 0).2 (by simpa using m)
  exact core_arithmetic_eq_lem_15176 o (by simp [hπ, e, smul_smul, mul_comm])

omit [Fintype ι] in
private theorem ComplexAnalyticNs28.complex_analytic_eq_lem_648 (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ') {z u v : Fin g → ℂ}
    (e : ∃ a : ℂ, f z = a • f' u) : u - v ∈ Λ' ↔ ∃ a : ℂ, f z = a • f' v := by
  obtain ⟨a, e⟩ := e
  rw [← h'.fibre]
  exact ⟨fun ⟨c, k⟩ => ⟨a * c, by rw [e, k, mul_smul]⟩,
    fun ⟨c, k⟩ => ⟨a⁻¹ * c, by rw [mul_smul, ← k, e, inv_smul_smul₀ (h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 e)]⟩⟩

omit [Fintype ι] in
private theorem ComplexAnalyticNs28.core_arithmetic_mem_of_norm_lem (h : ComplexAnalyticNs28 f Λ) {z w : Fin g → ℂ} {x : ι → ℂ} (e : ∃ a : ℂ,
    f z = a • x)
    (e' : ∃ a : ℂ, f w = a • x) : z - w ∈ Λ := by
  obtain ⟨a, e⟩ := e
  obtain ⟨c, e'⟩ := e'
  exact (h.fibre z w).1 ⟨a * c⁻¹, by rw [mul_smul, e', inv_smul_smul₀ (h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 e'), e]⟩

private theorem ComplexAnalyticNs28.convex_measure_prop_lem_20 (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ') (k : ∀ z, ∃ z', ∃ a : ℂ,
    f z = a • f' z')
    (w : Fin g → ℂ) : ∃ P, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z) := by
  obtain ⟨w', c, e⟩ := k w
  obtain ⟨p, q, ap, -, -, hx⟩ := h'.convex_measure_exists_lem_112 w' (h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 e)
  rw [← e] at ap hx
  exact ⟨p ∘ f, ap.comp (h.core_arithmetic_le_lem_4 w),
    ((h.core_arithmetic_le_lem_4 w).continuousAt.eventually hx).mono fun z hz => ⟨_, hz (k z)⟩⟩

private theorem ComplexAnalyticNs28.deriv_eq_of_cont_lem (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ') {P Q : (Fin g → ℂ) →
    Fin g → ℂ}
    {w : Fin g → ℂ} (mvpoly_poly_eq_lem_1628 : ContinuousAt P w) (IsZmodLePred10 : ContinuousAt Q w)
    (hP : ∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z)) (hQ : ∀ᶠ z in 𝓝 w, ∃ a : ℂ,
      f z = a • f' (Q z)) :
    fderiv ℂ P w = fderiv ℂ Q w := by
  have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ' :=
    (hP.and hQ).mono fun z hz => (h.complex_analytic_eq_lem_648 h' hz.1).2 hz.2
  have t : Tendsto (fun z => P z - Q z - (P w - Q w)) (𝓝 w) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.2 (mvpoly_poly_eq_lem_1628.sub IsZmodLePred10).tendsto
  rw [← fderiv_add_const (f := Q) (P w - Q w)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [m, t.eventually h'.complex_analytic_eventually_lem] with z z₁ z₂
  rw [← sub_eq_zero.1 (z₂ (Λ'.sub_mem z₁ m.self_of_nhds)), add_sub_cancel]

private theorem ComplexAnalyticNs28.deriv_eventually_lem (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ')
    (k : ∀ z, ∃ z', ∃ a : ℂ, f z = a • f' z') :
      ∃ T : (Fin g → ℂ) →L[ℂ] Fin g → ℂ, ∀ w, ∃ P, AnalyticAt ℂ P w ∧
      (∀ᶠ z in 𝓝 w, ∃ a : ℂ, f z = a • f' (P z)) ∧ ∀ᶠ z in 𝓝 w, fderiv ℂ P z = T := by
  choose P absAbsDef_14 hP using h.convex_measure_prop_lem_20 h' k
  have sum_ne_zero_of_abs_lem (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(absAbsDef_14 w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact h.deriv_eq_of_cont_lem h' (absAbsDef_14 z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (absAbsDef_14 w).fderiv.differentiableAt.congr_of_eventuallyEq (sum_ne_zero_of_abs_lem w)
  have convex_measure_exists_lem_240 (z w) (m : z - w ∈ Λ) : fderiv ℂ (P z) z = fderiv ℂ (P w) w := by
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    rw [← fderiv_comp_add_right]
    refine h.deriv_eq_of_cont_lem h' ((absAbsDef_14 _).continuousAt.comp c) (absAbsDef_14 w).continuousAt ?_ (hP w)
    filter_upwards [c.eventually (hP (w + v))] with x ⟨a, e⟩
    obtain ⟨b, e'⟩ := (h.fibre x (x + v)).2 (by simpa using m)
    exact ⟨b * a, by rw [e', e, mul_smul]⟩
  obtain ⟨K, hK, cover⟩ := h.compact
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    exact ⟨w, hw, (convex_measure_exists_lem_240 z w m).symm⟩))
  exact ⟨T, fun w => ⟨P w, absAbsDef_14 w, hP w, (sum_ne_zero_of_abs_lem w).mono fun z hz => hz ▸ hT z⟩⟩

theorem ComplexAnalyticNs28.complex_analytic_eq_lem_242 (h : ComplexAnalyticNs28 f Λ) (h' : ComplexAnalyticNs28 f' Λ') (k : ∀ z, ∃ z', ∃ a : ℂ,
    f z = a • f' z')
    (k₀ : ∃ a : ℂ, f 0 = a • f' 0) : ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ Λ' ↔ v ∈ Λ) ∧
      ∀ z, ∃ a : ℂ, f z = a • f' (T z) := by
  obtain ⟨T, hT⟩ := h.deriv_eventually_lem h' k
  have lc : IsLocallyConstant fun z => ∃ a : ℂ, f z = a • f' (T z) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨P, absAbsDef_14, hP, d⟩ := hT w
    obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 (absAbsDef_14.eventually_analyticAt.and d)
    filter_upwards [hP, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    have e : P z - T z = P w - T w := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
      (f := fun x => P x - T x) (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt, (hr x hx).2, T.fderiv,
          sub_self,
          Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀)
    rw [← h.complex_analytic_eq_lem_648 h' z₁, ← h.complex_analytic_eq_lem_648 h' hP.self_of_nhds, e]
  have all (z) : ∃ a : ℂ, f z = a • f' (T z) := by
    rw [lc.apply_eq_of_preconnectedSpace z 0, map_zero]
    exact k₀
  have mem (v) : T v ∈ Λ' ↔ v ∈ Λ := by
    rw [← sub_zero (T v), h.complex_analytic_eq_lem_648 h' (all v)]
    refine ⟨fun e => sub_zero v ▸ h.core_arithmetic_mem_of_norm_lem e k₀, fun m => ?_⟩
    obtain ⟨a, e⟩ := k₀
    obtain ⟨b, e'⟩ := (h.fibre v 0).2 (by simpa using m)
    exact ⟨b * a, by rw [e', e, mul_smul]⟩
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v core_arithmetic_eq_lem_15176 => by
    have t : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)
    obtain ⟨s, e, s₀⟩ := (((t.eventually h.complex_analytic_eventually_lem).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    exact (smul_eq_zero.1 (e ((mem _).1 (by simp [core_arithmetic_eq_lem_15176])))).resolve_left s₀
  exact ⟨LinearEquiv.ofInjectiveEndo T.toLinearMap inj, mem, all⟩

end CoreArithmeticNs2522

end
