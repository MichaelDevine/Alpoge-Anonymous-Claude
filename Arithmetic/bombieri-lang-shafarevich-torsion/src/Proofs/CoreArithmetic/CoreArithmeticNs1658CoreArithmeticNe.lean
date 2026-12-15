import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1658
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : CoreArithmeticNs1920 N} {y : E n}

theorem core_arithmetic_ne_zero_lem_282 {x : E N} (h : x ≠ 0) : tensorLiouvilleDef_126 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem core_arithmetic_eq_lem_12872 (a b : ℂ) (x z : E N) : tensorLiouvilleDef_126 (a • x) (b • z) = star a * b * tensorLiouvilleDef_126 x z := by
  rw [tensorLiouvilleDef_126, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, tensorLiouvilleDef_126]
theorem tensor_liouville_eq_lem_436 (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => tensorLiouvilleDef_126 (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem matrix_linear_exists_lem_470 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def convexMeasureDef_652 (g : CoreArithmeticNs1920 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := tensorLiouvilleDef_126 (g *ᵥ p₀ y) (p (φ y)) * (tensorLiouvilleDef_126 (p₀ y) (p₀ y))⁻¹
def W (g : CoreArithmeticNs1920 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, tensorLiouvilleDef_76 p (φ y) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L fderiv ℝ φ y) - ∑ j, tensorLiouvilleDef_76 p₀ y j • mvpoly_poly_tot_deg_le_lem_236 j + -((convexMeasureDef_652 g p₀ p φ y)⁻¹ • fderiv ℝ (convexMeasureDef_652 g p₀ p φ) y)
theorem artin_galois_exists_lem_382 (h : IsDerivEqZeroPred8 p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem core_arithmetic_eq_lem_20262 (a₀ : IsDerivEqZeroPred8 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (convexMeasureDef_652 g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (tensor_liouville_eq_lem_436 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((tensor_liouville_eq_lem_436 c c).inv (core_arithmetic_ne_zero_lem_282 (artin_galois_exists_lem_382 a₀)))
theorem core_arithmetic_eq_lem_16174 (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, tensorLiouvilleDef_76 p y j * v j = tensorLiouvilleDef_126 (p y) (fderiv ℝ p y v) / tensorLiouvilleDef_126 (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • derivDef p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, derivDef]
  rw [e, tensorLiouvilleDef_126, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem core_arithmetic_eq_lem_15176 (a : IsDerivEqZeroPred8 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, tensorLiouvilleDef_76 p' (τ y) j * fderiv ℝ τ y v j = ∑ j, tensorLiouvilleDef_76 p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((matrix_linear_exists_lem_470 a').comp y (matrix_linear_exists_lem_470 t)).unique (((matrix_linear_exists_lem_470 u).smul (matrix_linear_exists_lem_470 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := core_arithmetic_ne_zero_lem_282 (artin_galois_exists_lem_382 a)
  have := star_ne_zero.2 s0
  rw [core_arithmetic_eq_lem_16174 a', core_arithmetic_eq_lem_16174 a.1, k, w, show ∀ x b c : E N, tensorLiouvilleDef_126 x (b + c) = tensorLiouvilleDef_126 x b + tensorLiouvilleDef_126 x c from fun _ _ _ => dotProduct_add _ _ _, core_arithmetic_eq_lem_12872, core_arithmetic_eq_lem_12872, core_arithmetic_eq_lem_12872]
  field_simp
theorem deriv_eq_lem_378 (a₀ : IsDerivEqZeroPred8 p₀ y) (a : IsDerivEqZeroPred8 p (φ y)) (h_ne_zero_hyp_1068 : IsDerivEqZeroPred8 p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : convexMeasureDef_652 g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have polynomial_rings_prop_lem_664 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * convexMeasureDef_652 g p₀' p' φ' (τ₀ z) = s (φ z) * convexMeasureDef_652 g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [convexMeasureDef_652, convexMeasureDef_652, b, c.2, f.2, mulVec_smul, core_arithmetic_eq_lem_12872, core_arithmetic_eq_lem_12872, mul_inv]
    generalize (tensorLiouvilleDef_126 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have linear_recurrence_eq_lem_486 : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((polynomial_rings_prop_lem_664 d').comp y (matrix_linear_exists_lem_470 t₀)).unique (((matrix_linear_exists_lem_470 t).comp y (polynomial_rings_prop_lem_664 d)).congr_of_eventuallyEq e)) v
  have linear_recurrence_eq_lem_500 : s₀ y * fderiv ℝ (convexMeasureDef_652 g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + convexMeasureDef_652 g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (convexMeasureDef_652 g p₀ p φ) y v + convexMeasureDef_652 g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((matrix_linear_exists_lem_470 u₀).mul ((polynomial_rings_prop_lem_664 (core_arithmetic_eq_lem_20262 h_ne_zero_hyp_1068 a' d')).comp y (matrix_linear_exists_lem_470 t₀))).unique
      ((((matrix_linear_exists_lem_470 u).comp y (polynomial_rings_prop_lem_664 d)).mul (polynomial_rings_prop_lem_664 (core_arithmetic_eq_lem_20262 a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have linear_recurrence_eq_lem_320 := core_arithmetic_eq_lem_15176 a₀ h_ne_zero_hyp_1068.1 t₀ u₀ e₀ v
  have linear_recurrence_eq_lem_844 := core_arithmetic_eq_lem_15176 a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have linear_recurrence_eq_lem_372 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have core_arithmetic_le_of_matrix_zmod_lem := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq linear_recurrence_eq_lem_500))
  simp only [W, mvpoly_poly_tot_deg_le_lem_236, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [linear_recurrence_eq_lem_486, w, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, core_arithmetic_le_of_matrix_zmod_lem, linear_recurrence_eq_lem_372]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → MatrixLinearNs2040 N} {ε : M → CoreArithmeticNs1920 N} {c c' : ComplexAnalyticNs64 n M} {x : M}
theorem matrix_linear_eventually_of_cont_lem (h : ConvexMeasureNs1122 G ε c p x) : ∀ᶠ x' in 𝓝 x, ConvexMeasureNs1122 G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem mvpoly_poly_deriv_eq_lem_24 [ChartedSpace (E n) M] (h : IsDiffMemPred c) (h' : IsDiffMemPred c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    mvpoly_poly_eq_lem_4 (chartAt (E n) x) c' (chartAt (E n) x x) ∘L mvpoly_poly_eq_lem_4 c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1658

open ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1658 in
theorem ProjectiveVarieties.CoreArithmeticNs3214.core_arithmetic_mem_lem_704 : ProjectiveVarieties.CoreArithmeticNs3214.IsDerivSumIffPred2 → ProjectiveVarieties.CoreArithmeticNs3214.IsTensorLiouvilleEventuallyPred8 → ProjectiveVarieties.CoreArithmeticNs3214.IsTensorLiouvilleEventuallyPred6 := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r matrix_linear_le_lem_2338 using h
  have mvpolyPolyMvpolyDef_202 : ∀ {e : ComplexAnalyticNs64 n Z₀.M} (e' : ComplexAnalyticNs64 n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L mvpoly_poly_eq_lem_4 (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, tensorLiouvilleDef_76 (p₀ x), tensorLiouvilleDef_76 (p x), fun y => -Complex.log (convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have abelianHeightsDef_526 : convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [convexMeasureDef_652, mvpolyPolyMvpolyDef_202 _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (core_arithmetic_ne_zero_lem_282 (artin_galois_exists_lem_382 (q₀ x).2.self_of_nhds.1)))
  have cr := (core_arithmetic_eq_lem_20262 (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [mvpolyPolyMvpolyDef_202 _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (matrix_linear_le_lem_2338 x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ abelianHeightsDef_526]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (matrix_linear_eventually_of_cont_lem (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (matrix_linear_eventually_of_cont_lem (q x))), matrix_linear_le_lem_2338 x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : IsDerivEqZeroPred8 (p₀ x) y := (congrArg (IsDerivEqZeroPred8 (p₀ x)) e).mp a.2.self_of_nhds.1
  have ideal_norm_ideal_iff_lem := core_arithmetic_eq_lem_20262 (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (ideal_norm_ideal_iff_lem.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => convexMeasureDef_652 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((ideal_norm_ideal_iff_lem.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero abelianHeightsDef_526)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := mvpoly_poly_deriv_eq_lem_24 (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (deriv_eq_lem_378 (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (matrix_linear_le_lem_2338 _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (mvpolyPolyMvpolyDef_202 _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (matrix_linear_eventually_of_cont_lem (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (matrix_linear_eventually_of_cont_lem b))] with z v w
    exact (mvpolyPolyMvpolyDef_202 _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)
