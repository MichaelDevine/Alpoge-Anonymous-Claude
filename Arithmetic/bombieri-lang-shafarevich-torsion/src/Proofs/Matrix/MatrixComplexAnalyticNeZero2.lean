import Proofs.MvPolynomial.MvpolyMatrixDet30
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix aux_sym_4033 aux_sym_4033.aux_sym_8701
open scoped ContDiff ComplexOrder
namespace aux_sym_7646.aux_sym_8701.AuxNs2828
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : aux_sym_5046 N} {y : E n}

theorem aux_sym_4052 {x : E N} (h : x ≠ 0) : aux_sym_6129 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem aux_sym_5674 (a b : ℂ) (x z : E N) : aux_sym_6129 (a • x) (b • z) = star a * b * aux_sym_6129 x z := by
  rw [aux_sym_6129, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, aux_sym_6129]
theorem aux_sym_5121 (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => aux_sym_6129 (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem aux_sym_3555 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def aux_sym_8154 (g : aux_sym_5046 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := aux_sym_6129 (g *ᵥ p₀ y) (p (φ y)) * (aux_sym_6129 (p₀ y) (p₀ y))⁻¹
def W (g : aux_sym_5046 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, aux_sym_3103 p (φ y) j • (aux_sym_9322 j ∘L fderiv ℝ φ y) - ∑ j, aux_sym_3103 p₀ y j • aux_sym_9322 j + -((aux_sym_8154 g p₀ p φ y)⁻¹ • fderiv ℝ (aux_sym_8154 g p₀ p φ) y)
theorem aux_sym_4572 (h : auxDef_8270 p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem of_complex_analytic_lem_15 (a₀ : auxDef_8270 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (aux_sym_8154 g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (aux_sym_5121 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((aux_sym_5121 c c).inv (aux_sym_4052 (aux_sym_4572 a₀)))
theorem aux_sym_6979 (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, aux_sym_3103 p y j * v j = aux_sym_6129 (p y) (fderiv ℝ p y v) / aux_sym_6129 (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • aux_decl_36 p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, aux_decl_36]
  rw [e, aux_sym_6129, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem aux_sym_6589 (a : auxDef_8270 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, aux_sym_3103 p' (τ y) j * fderiv ℝ τ y v j = ∑ j, aux_sym_3103 p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((aux_sym_3555 a').comp y (aux_sym_3555 t)).unique (((aux_sym_3555 u).smul (aux_sym_3555 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := aux_sym_4052 (aux_sym_4572 a)
  have := star_ne_zero.2 s0
  rw [aux_sym_6979 a', aux_sym_6979 a.1, k, w, show ∀ x b c : E N, aux_sym_6129 x (b + c) = aux_sym_6129 x b + aux_sym_6129 x c from fun _ _ _ => dotProduct_add _ _ _, aux_sym_5674, aux_sym_5674, aux_sym_5674]
  field_simp
theorem deriv_eq_of_complex_analytic_lem_4 (a₀ : auxDef_8270 p₀ y) (a : auxDef_8270 p (φ y)) (h_step_29319 : auxDef_8270 p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : aux_sym_8154 g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have aux_sym_3724 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * aux_sym_8154 g p₀' p' φ' (τ₀ z) = s (φ z) * aux_sym_8154 g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [aux_sym_8154, aux_sym_8154, b, c.2, f.2, mulVec_smul, aux_sym_5674, aux_sym_5674, mul_inv]
    generalize (aux_sym_6129 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have aux_sym_5336 : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((aux_sym_3724 d').comp y (aux_sym_3555 t₀)).unique (((aux_sym_3555 t).comp y (aux_sym_3724 d)).congr_of_eventuallyEq e)) v
  have aux_sym_5555 : s₀ y * fderiv ℝ (aux_sym_8154 g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + aux_sym_8154 g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (aux_sym_8154 g p₀ p φ) y v + aux_sym_8154 g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((aux_sym_3555 u₀).mul ((aux_sym_3724 (of_complex_analytic_lem_15 h_step_29319 a' d')).comp y (aux_sym_3555 t₀))).unique
      ((((aux_sym_3555 u).comp y (aux_sym_3724 d)).mul (aux_sym_3724 (of_complex_analytic_lem_15 a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have aux_sym_3657 := aux_sym_6589 a₀ h_step_29319.1 t₀ u₀ e₀ v
  have aux_sym_9236 := aux_sym_6589 a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have aux_sym_4183 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have aux_sym_7150 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq aux_sym_5555))
  simp only [W, aux_sym_9322, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [aux_sym_5336, w, aux_sym_3657, aux_sym_9236, aux_sym_7150, aux_sym_4183]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → aux_sym_7951 N} {ε : M → aux_sym_5046 N} {c c' : AuxStruct121 n M} {x : M}
theorem aux_decl_609 (h : aux_sym_5591 G ε c p x) : ∀ᶠ x' in 𝓝 x, aux_sym_5591 G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem aux_sym_1457 [ChartedSpace (E n) M] (h : complexDerivDef_28 c) (h' : complexDerivDef_28 c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    aux_sym_79 (chartAt (E n) x) c' (chartAt (E n) x x) ∘L aux_sym_79 c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end aux_sym_7646.aux_sym_8701.AuxNs2828

open aux_sym_7646.aux_sym_8701.AuxNs2828 in
theorem aux_sym_7646.aux_sym_8701.aux_lem_18177 : aux_sym_7646.aux_sym_8701.complexAnalyticDerivDef_6 → aux_sym_7646.aux_sym_8701.complexAnalyticEventuallyDef_16 → aux_sym_7646.aux_sym_8701.auxDef_10248 := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r aux_sym_10448 using h
  have aux_sym_5223 : ∀ {e : AuxStruct121 n Z₀.M} (e' : AuxStruct121 n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L aux_sym_79 (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, aux_sym_3103 (p₀ x), aux_sym_3103 (p x), fun y => -Complex.log (aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have aux_sym_6612 : aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [aux_sym_8154, aux_sym_5223 _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (aux_sym_4052 (aux_sym_4572 (q₀ x).2.self_of_nhds.1)))
  have cr := (of_complex_analytic_lem_15 (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [aux_sym_5223 _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (aux_sym_10448 x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ aux_sym_6612]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (aux_decl_609 (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (aux_decl_609 (q x))), aux_sym_10448 x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : auxDef_8270 (p₀ x) y := (congrArg (auxDef_8270 (p₀ x)) e).mp a.2.self_of_nhds.1
  have aux_sym_1371 := of_complex_analytic_lem_15 (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (aux_sym_1371.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => aux_sym_8154 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((aux_sym_1371.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero aux_sym_6612)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := aux_sym_1457 (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (deriv_eq_of_complex_analytic_lem_4 (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (aux_sym_10448 _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (aux_sym_5223 _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (aux_decl_609 (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (aux_decl_609 b))] with z v w
    exact (aux_sym_5223 _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)
