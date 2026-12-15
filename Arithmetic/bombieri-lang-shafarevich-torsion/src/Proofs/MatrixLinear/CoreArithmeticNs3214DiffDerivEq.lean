import Proofs.TensorLiouville.CoreArithmeticNs3214Det6

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1368
variable {n : ℕ}

def diff_deriv_eq_lem (A : E n →L[ℝ] E n) : ℂ := (matrix_linear_eq_lem_128 (A - norm_sum_le_lem A)).det

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (X : E n →L[ℝ] E n) : IsConvexMeasureEqPred100 (X - norm_sum_le_lem X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [norm_sum_le_lem, MatrixLinearNs1444, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem cont_matrix_eq_lem_20 : matrix_linear_eq_lem_128 (.id ℝ (E n)) = 1 := by
  ext i j
  simp [matrix_linear_eq_lem_128, Pi.single_apply, Matrix.one_apply]

theorem cont_eq_lem : Continuous (diff_deriv_eq_lem : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((MatrixLinearNs1444 n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : IsDetNormNeZeroPred)
include g
theorem det_eq_lem_312 {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) (X : E n →L[ℝ] E n) : diff_deriv_eq_lem (A ∘L X) = (matrix_linear_eq_lem_128 A).det * diff_deriv_eq_lem X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [diff_deriv_eq_lem, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, diff_deriv_eq_lem]
theorem cont_matrix_det_eq_lem_4 {A : E n →L[ℝ] E n} (h : IsConvexMeasureEqPred100 A) (X : E n →L[ℝ] E n) : diff_deriv_eq_lem (X ∘L A) = diff_deriv_eq_lem X * (matrix_linear_eq_lem_128 A).det := by
  rw [diff_deriv_eq_lem, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 X)).2.2.1, Matrix.det_mul, diff_deriv_eq_lem]
theorem matrix_det_eq_lem_330 : diff_deriv_eq_lem (.id ℝ (E n)) = 1 := by
  rw [diff_deriv_eq_lem, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, cont_matrix_eq_lem_20, Matrix.det_one]
end

variable {Z₀ Z : MatrixLinearNs2890 n}
def deriv_eq_zero_lem (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  diff_deriv_eq_lem (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem matrix_linear_eq_lem_12328 (g : IsDetNormNeZeroPred) (d : IsPolynomialRingsEqPred600) (x : Z.M) : deriv_eq_zero_lem (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg diff_deriv_eq_lem this).trans (matrix_det_eq_lem_330 g)

theorem core_arithmetic_eq_lem_236 (g : IsDetNormNeZeroPred) (d : IsPolynomialRingsEqPred600) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : ComplexAnalyticNs64 n Z₀.M} {c : ComplexAnalyticNs64 n Z.M} (h₀ : IsDiffMemPred c₀) (h : IsDiffMemPred c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    deriv_eq_zero_lem Φ x * (matrix_linear_eq_lem_128 (toP c₀ (c₀ x))).det = (matrix_linear_eq_lem_128 (toP c (c (Φ x)))).det * diff_deriv_eq_lem A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (convexMeasureDef_260 c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [convexMeasureDef_260, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have core_arithmetic_le_lem_3474 := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [deriv_eq_zero_lem, q.fderiv_eq, core_arithmetic_le_lem_3474.fderiv, det_eq_lem_312 g (((d n Z).1 c h).2 _ (c.map_source m)).1, cont_matrix_det_eq_lem_4 g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, cont_matrix_eq_lem_20, Matrix.det_one, mul_one]

def CoreArithmeticNs3170 (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M) (l r : Z₀.M → ℂ), IsDiffMemPred c₀ ∧ IsDiffMemPred c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, deriv_eq_zero_lem Φ x' * (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det =
      (matrix_linear_eq_lem_128 (toP c (c (Φ x')))).det * l x' ∧ (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det ≠ 0 ∧ deriv_eq_zero_lem Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem matrix_linear_exists_of_poly_lem {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : IsTensorLiouvilleExistsPred8 a Z₀ Γ₀) (h : ∀ x, CoreArithmeticNs3170 a Γ₀ Γ Φ x) :
    IsContDetExistsPred a Γ₀ Γ Φ := by
  have d0 : ∀ x, deriv_eq_zero_lem Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, abelianHeightsDef_526, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at abelianHeightsDef_526
    exact lt_irrefl _ abelianHeightsDef_526
  refine ⟨fun x => (deriv_eq_zero_lem Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / deriv_eq_zero_lem Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, abelianHeightsDef_526, e⟩ := h x
  have convexMeasureDef_642 : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl abelianHeightsDef_526)).div cl convexMeasureDef_642.self_of_nhds).congr ?_⟩
  filter_upwards [e, convexMeasureDef_642] with x' q z
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q
  have := d0 x'
  rw [matrix_linear_ne_zero_lem_334, Pi.div_apply, mul_div_assoc', div_div, witt_subspace_eq_lem_336, mul_div_mul_left _ _ (left_ne_zero_of_mul (witt_subspace_eq_lem_336 ▸ mul_ne_zero this core_arithmetic_exists_lem_182))]

end MatrixLinearNs1368
open MatrixLinearNs1368

theorem matrix_linear_eq_lem_13838 : PolynomialRingsNs32 → IsDetExistsPred36 → IsContExistsPred4 := by
  intro K polynomial_rings_lt_lem_158 n a B _ _ _ O Z s Φ Γ hs hp H
  have mvpolyPolyIdealDef_138 := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, CoreArithmeticNs3170 a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => matrix_linear_exists_of_poly_lem mvpolyPolyIdealDef_138 fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, h_step_hyp_41280, h_step_hyp_36044, h₀, hc, h_mem_hyp_3732, cF, m, coreArithmeticDef_1244, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => diff_deriv_eq_lem (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / detDef_6 a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have h_cont_mem_hyp_6 : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (cont_eq_lem.comp_continuousOn
    ((h_mem_hyp_3732.continuousOn_fderiv_of_isOpen h_step_hyp_41280 (by simp)).clm_comp continuousOn_const)).continuousAt (h_step_hyp_41280.mem_nhds h)
  have matrixDef_284 : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (polynomial_rings_lt_lem_158 n a _ _ mvpolyPolyIdealDef_138).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (h_step_hyp_41280.mem_nhds h)).mul ((h_cont_mem_hyp_6 _ h).pow a)).div
      (ContinuousAt.comp (g := detDef_6 a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → deriv_eq_zero_lem (Φ t) x' * (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det =
      (matrix_linear_eq_lem_128 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det ≠ 0 ∧
        deriv_eq_zero_lem (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := core_arithmetic_eq_lem_236 K.MatrixLinearNs1222 K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((h_mem_hyp_3732.contDiffAt (h_step_hyp_41280.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (h_step_hyp_41280.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : deriv_eq_zero_lem (Φ t) x' * (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det = (matrix_linear_eq_lem_128 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (matrix_linear_eq_lem_128 (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((polynomial_rings_lt_lem_158 n a _ _ mvpolyPolyIdealDef_138).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow mvpolyPolyIdealDef_138.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← matrix_linear_eq_lem_9940, ← e2, detDef_6, detDef_6, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (deriv_eq_zero_lem _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m coreArithmeticDef_1244).2.2, hs, matrix_linear_eq_lem_12328 K.MatrixLinearNs1222 K.D1, one_pow, one_mul]
    exact div_self (mvpolyPolyIdealDef_138.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (matrixDef_284 x m _ coreArithmeticDef_1244)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (h_step_hyp_41280.mem_nhds coreArithmeticDef_1244), T.eventually pos]
    with z m' h abelianHeightsDef_526 ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (h_cont_mem_hyp_6 _ h).tendsto.comp T', (matrixDef_284 _ m' _ h).tendsto.comp T', abelianHeightsDef_526, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (h_step_hyp_41280.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end ProjectiveVarieties.CoreArithmeticNs3214
