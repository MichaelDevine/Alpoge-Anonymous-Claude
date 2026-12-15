import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace SchemesCurvesNs568
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem core_arithmetic_eq_lem_2898 (X : E n →L[ℝ] E n) (v : E n) : norm_sum_le_lem X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem cont_eq_lem_324 (X Y : E n →L[ℝ] E n) : norm_sum_le_lem (X - Y) = norm_sum_le_lem X - norm_sum_le_lem Y := ContinuousLinearMap.ext fun v => by
  simp only [core_arithmetic_eq_lem_2898, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem cont_eq_zero_lem_12 (X Y : E n →L[ℝ] E n) : norm_sum_le_lem (X + Y) = norm_sum_le_lem X + norm_sum_le_lem Y := ContinuousLinearMap.ext fun v => by
  simp only [core_arithmetic_eq_lem_2898, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem cont_eq_zero_lem_4 (h : IsConvexMeasureEqPred100 A) : norm_sum_le_lem A = 0 := ContinuousLinearMap.ext fun v => by
  rw [core_arithmetic_eq_lem_2898, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem diff_cont_deriv_eq_lem (h : IsConvexMeasureEqPred100 A) (X : E n →L[ℝ] E n) : norm_sum_le_lem (A ∘L X) = A ∘L norm_sum_le_lem X := ContinuousLinearMap.ext fun v => by
  simp only [core_arithmetic_eq_lem_2898, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem diff_deriv_eq_lem_8 {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : IsConvexMeasureEqPred100 (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem matrix_linear_prop_of_matrix_lem {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : norm_sum_le_lem (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L norm_sum_le_lem (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := cont_eq_zero_lem_4 (diff_deriv_eq_lem_8 h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, cont_eq_lem_324, cont_eq_zero_lem_12, diff_cont_deriv_eq_lem (diff_deriv_eq_lem_8 a.differentiableAt), sub_eq_zero] at z
  rw [z, cont_eq_zero_lem_4 (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : ComplexAnalyticNs64 n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem core_arithmetic_mem_lem_1114 (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : ComplexAnalyticNs64 n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem core_arithmetic_mem_lem_676 (m : x ∈ c.source) (c' : ComplexAnalyticNs64 n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem deriv_eq_lem_46 (m : x ∈ c.source) : mvpoly_poly_eq_lem_4 c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem abelian_heights_lt_lem_46 (h : IsDiffMemPred c) (h' : IsDiffMemPred c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((core_arithmetic_mem_lem_676 m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (core_arithmetic_mem_lem_1114 m (mem_chart_source _ x) c')
theorem artin_galois_prop_lem_1672 (h : IsDiffMemPred c) (h' : IsDiffMemPred c') (m : x ∈ c.source) (m' : x ∈ c'.source) : IsMatrixLinearEventuallyPred26 (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := abelian_heights_lt_lem_46 h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem log_card_sum_le_lem (h : IsDiffMemPred c) (h' : IsDiffMemPred c') (h'' : IsDiffMemPred c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    mvpoly_poly_eq_lem_4 c' c'' (c' x) ∘L mvpoly_poly_eq_lem_4 c c' (c x) = mvpoly_poly_eq_lem_4 c c'' (c x) := by
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, (core_arithmetic_mem_lem_1114 m m' c'').fderiv_eq, fderiv_comp (c x) ((core_arithmetic_mem_lem_676 m c').symm ▸ (abelian_heights_lt_lem_46 h' h'' m' m'').restrictScalars ℝ) ((abelian_heights_lt_lem_46 h h' m m').restrictScalars ℝ), core_arithmetic_mem_lem_676 m]
theorem core_arithmetic_eq_lem_16174 (p : IsDiffMemPred (chartAt (E n) x)) (h : IsDiffMemPred c) (h' : IsDiffMemPred c') (m : x ∈ c.source) (m' : x ∈ c'.source) : convexMeasureDef_260 c (c x) ∘L toP c' (c' x) = mvpoly_poly_eq_lem_4 c' c (c' x) := by
  rw [convexMeasureDef_260, toP, c.left_inv m, c'.left_inv m', log_card_sum_le_lem h' p h m' (mem_chart_source _ x) m]

theorem _root_.ProjectiveVarieties.CoreArithmeticNs3214.core_arithmetic_exists_lem_946 : IsTensorLiouvilleEqPred4 → IsTensorLiouvilleEventuallyPred := by
  intro matrix_linear_eq_lem_6810 n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : ComplexAnalyticNs64 n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L convexMeasureDef_260 (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := matrix_linear_prop_of_matrix_lem (matrix_linear_eq_lem_6810 n _ _ _ (artin_galois_prop_lem_1672 p p' m m')) (s.differentiableAt (by simp)) ((core_arithmetic_mem_lem_676 m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [core_arithmetic_mem_lem_676 m] at r
    have u : convexMeasureDef_224 (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L convexMeasureDef_260 (k x) (k x x)) c (c z) = mvpoly_poly_eq_lem_4 (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L mvpoly_poly_eq_lem_4 c (k z) (c z) := by
      rw [convexMeasureDef_224, c.left_inv m, ← core_arithmetic_eq_lem_16174 (Z.artin_galois_prop_lem_1672 z) p p' m m', ← core_arithmetic_eq_lem_16174 (Z.artin_galois_prop_lem_1672 z) p' p m' m]
      rfl
    rw [u, diff_cont_deriv_eq_lem (A := mvpoly_poly_eq_lem_4 _ _ _) (diff_deriv_eq_lem_8 (abelian_heights_lt_lem_46 p' p m' m)), show norm_sum_le_lem (_ ∘L mvpoly_poly_eq_lem_4 c (k z) (c z)) = mvpoly_poly_eq_lem_4 c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      log_card_sum_le_lem p p' p m m' m, deriv_eq_lem_46 m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : convexMeasureDef_910 (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [convexMeasureDef_910, (k x).left_inv m, h _ _ _ _ z (q z) r, ← core_arithmetic_eq_lem_16174 (Z.artin_galois_prop_lem_1672 z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), cont_eq_lem_324, ← a.2, ← b.2, ← cont_eq_lem_324, convexMeasureDef_224, convexMeasureDef_224, convexMeasureDef_224, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end SchemesCurvesNs568
end ProjectiveVarieties.CoreArithmeticNs3214
