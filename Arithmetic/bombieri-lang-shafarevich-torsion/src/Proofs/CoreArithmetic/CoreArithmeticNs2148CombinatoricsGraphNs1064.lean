import Proofs.CoreArithmetic.CoreArithmeticNs2360LinearRecurrenceLe
import Proofs.CoreArithmetic.CoreArithmeticNs1658CoreArithmeticNe
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2148
open CoreArithmeticNs1658 (core_arithmetic_ne_zero_lem_282 core_arithmetic_eq_lem_12872 tensor_liouville_eq_lem_436 matrix_linear_exists_lem_470 convexMeasureDef_652 W core_arithmetic_eq_lem_16174)
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : CoreArithmeticNs1920 N} {y : E n}

def CombinatoricsGraphNs1064 (p : E n → E N) (y : E n) : Prop := AnalyticAt ℂ p y ∧ p y ≠ 0
theorem core_arithmetic_eq_lem_20262 (a₀ : CombinatoricsGraphNs1064 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (convexMeasureDef_652 g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (tensor_liouville_eq_lem_436 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((tensor_liouville_eq_lem_436 c c).inv (core_arithmetic_ne_zero_lem_282 a₀.2))
theorem core_arithmetic_eq_lem_15176 (a : CombinatoricsGraphNs1064 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, tensorLiouvilleDef_76 p' (τ y) j * fderiv ℝ τ y v j = ∑ j, tensorLiouvilleDef_76 p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((matrix_linear_exists_lem_470 a').comp y (matrix_linear_exists_lem_470 t)).unique (((matrix_linear_exists_lem_470 u).smul (matrix_linear_exists_lem_470 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := core_arithmetic_ne_zero_lem_282 a.2
  have := star_ne_zero.2 s0
  rw [core_arithmetic_eq_lem_16174 a', core_arithmetic_eq_lem_16174 a.1, k, w, show ∀ x b c : E N, tensorLiouvilleDef_126 x (b + c) = tensorLiouvilleDef_126 x b + tensorLiouvilleDef_126 x c from fun _ _ _ => dotProduct_add _ _ _, core_arithmetic_eq_lem_12872, core_arithmetic_eq_lem_12872, core_arithmetic_eq_lem_12872]
  field_simp
theorem deriv_eq_lem_378 {y₁ y₂ y₃ : E n} (b₁ : τ₀ y = y₁) (b₂ : φ y = y₂) (b₃ : φ' y₁ = y₃) (a₀ : CombinatoricsGraphNs1064 p₀ y) (a : CombinatoricsGraphNs1064 p y₂) (h_ne_zero_hyp_1068 : CombinatoricsGraphNs1064 p₀' y₁)
    (a' : AnalyticAt ℂ p' y₃) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ y₂) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s y₂) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' y₁)
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 y₂, s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : convexMeasureDef_652 g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' y₁ ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  subst b₁ b₂ b₃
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

variable {Z₀ Z : MatrixLinearNs2890 n} {e₀ : Z₀.M → CoreArithmeticNs1920 N} {e : Z.M → CoreArithmeticNs1920 N} {Φ : Z₀.M ≃ₜ Z.M} {c₀ d₀ : ComplexAnalyticNs64 n Z₀.M} {c d : ComplexAnalyticNs64 n Z.M} {x : Z₀.M}
theorem mvpolyPolyMvpolyDef_202 (m : x ∈ c₀.source) : (c ∘ Φ ∘ c₀.symm) (c₀ x) = c (Φ x) := congrArg (fun z => c (Φ z)) (c₀.left_inv m)
variable (o : TensorLiouvilleStruct18) (cl : IsMvpolyPolyCompactIffPred) (polynomial_rings_prop_lem_664 : IsConvexMeasureEqPred210 Φ) (q₀ : IsMatrixLinearEventuallyPred e₀ c₀ p₀ x) (q : IsMatrixLinearEventuallyPred e c p (Φ x))
include o polynomial_rings_prop_lem_664 q₀ q
theorem matrix_linear_le_lem_2338 : ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) (c₀ x) :=
  ((o.D1 n Z₀).2.2.2.1 c₀ (abs_le_of_sum_lem Φ c) ((o.D1 n Z₀).1 c₀ q₀.1).1 (((o.PolynomialRingsNs244 n Z₀ Z Φ).1 polynomial_rings_prop_lem_664).2 c ((o.D1 n Z).1 c q.1).1) x
    ⟨q₀.2.1, trivial, q.2.1⟩).1
theorem matrixMatrixDef_14 : ContDiffAt ℝ ∞ (convexMeasureDef_652 g p₀ p (c ∘ Φ ∘ c₀.symm)) (c₀ x) :=
  core_arithmetic_eq_lem_20262 (CoreArithmeticNs2360.val q₀).1 (by rw [mvpolyPolyMvpolyDef_202 q₀.2.1]; exact (CoreArithmeticNs2360.val q).1.1) (matrix_linear_le_lem_2338 o polynomial_rings_prop_lem_664 q₀ q)
include cl
theorem polynomial_rings_prop_of_matrix_det_lem_6 (r : convexMeasureDef_652 g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0) (l₀ : IsMatrixLinearEventuallyPred e₀ d₀ p₀' x) (l : IsMatrixLinearEventuallyPred e d p' (Φ x)) :
    W g p₀' p' (d ∘ Φ ∘ d₀.symm) (d₀ x) ∘L mvpoly_poly_eq_lem_4 c₀ d₀ (c₀ x) = W g p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) := by
  obtain ⟨s₀, u₀, f₀⟩ := CoreArithmeticNs2360.IsCoreArithmeticEqPred2 o cl q₀ l₀
  obtain ⟨s, u, f⟩ := CoreArithmeticNs2360.IsCoreArithmeticEqPred2 o cl q l
  refine deriv_eq_lem_378 (τ₀ := d₀ ∘ c₀.symm) (congrArg d₀ (c₀.left_inv q₀.2.1)) (mvpolyPolyMvpolyDef_202 q₀.2.1) (mvpolyPolyMvpolyDef_202 l₀.2.1) (CoreArithmeticNs2360.val q₀).1 (CoreArithmeticNs2360.val q).1 (CoreArithmeticNs2360.val l₀).1
    (CoreArithmeticNs2360.val l).1.1 (CoreArithmeticNs2360.matrix_linear_eq_lem_6810 o q₀.1 l₀.1 q₀.2.1 l₀.2.1) (CoreArithmeticNs2360.matrix_linear_eq_lem_6810 o q.1 l.1 q.2.1 l.2.1) u₀ u (matrix_linear_le_lem_2338 o polynomial_rings_prop_lem_664 q₀ q) (matrix_linear_le_lem_2338 o polynomial_rings_prop_lem_664 l₀ l) ?_ f₀ f r
  have t := c₀.tendsto_symm q₀.2.1
  filter_upwards [t.eventually (CoreArithmeticNs2360.ev l₀), t.eventually (Φ.continuous.continuousAt.eventually (CoreArithmeticNs2360.ev q))] with z v w
  exact (mvpolyPolyMvpolyDef_202 v.2.1).trans (congrArg d (c.left_inv w.2.1).symm)
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2148

namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs2148 in
open CoreArithmeticNs1658 (core_arithmetic_ne_zero_lem_282 convexMeasureDef_652 W) in
theorem core_arithmetic_eq_lem_25300 : TensorLiouvilleStruct18 → IsMvpolyPolyCompactIffPred → IsMatrixLinearNeZeroPred42 := by
  intro o cl n N Z₀ Z e₀ e γ₀ γ Φ i₀ i polynomial_rings_prop_lem_664 h
  choose P₀ Q₀ using fun x => (i₀.1 x).2 _ (Z₀.artin_galois_prop_lem_1672 x) (mem_chart_source _ x)
  choose P Q using fun x => (i.1 (Φ x)).2 _ (Z.artin_galois_prop_lem_1672 (Φ x)) (mem_chart_source _ _)
  refine ⟨fun x => W 1 (P₀ x) (P x) (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x), fun x c₀ c h₀ h₁ m₀ m₁ => ?_⟩
  obtain ⟨p₀, q₀⟩ := (i₀.1 x).2 c₀ h₀ m₀
  obtain ⟨p, q⟩ := (i.1 _).2 c h₁ m₁
  have abelianHeightsDef_526 : convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) ≠ 0 := by
    rw [convexMeasureDef_652, mvpolyPolyMvpolyDef_202 m₀, one_mulVec]
    refine mul_ne_zero ((((cl N Empty Empty.elim _).2.2.2.1 (CoreArithmeticNs2360.val q₀).1.2).2.2 _ (CoreArithmeticNs2360.val q).1.2).2.1 ?_) (inv_ne_zero (core_arithmetic_ne_zero_lem_282 (CoreArithmeticNs2360.val q₀).1.2))
    rw [(CoreArithmeticNs2360.val q₀).2, (CoreArithmeticNs2360.val q).2]
    exact h x
  generalize hr : convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) = ρ at abelianHeightsDef_526
  refine ⟨tensorLiouvilleDef_76 p₀, tensorLiouvilleDef_76 p, fun y => -Complex.log (convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹), (i₀.2 _ _ _ q₀).2, (i.2 _ _ _ q).2,
    (c₀.eventually_nhds _ m₀).2 ?_⟩
  have cr : ContinuousAt (fun z => convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹) x :=
    ((matrixMatrixDef_14 (g := 1) o polynomial_rings_prop_lem_664 q₀ q).continuousAt.comp (c₀.continuousAt m₀)).mul continuousAt_const
  have m0 : convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ x) * ρ⁻¹ ∈ Complex.slitPlane := by
    rw [hr, mul_inv_cancel₀ abelianHeightsDef_526]
    exact Complex.one_mem_slitPlane
  filter_upwards [CoreArithmeticNs2360.ev q₀, Φ.continuous.continuousAt.eventually (CoreArithmeticNs2360.ev q),
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with z a b m
  replace m : convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) (c₀ z) * ρ⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have ideal_norm_ideal_iff_lem := matrixMatrixDef_14 (g := 1) o polynomial_rings_prop_lem_664 a b
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp (c₀ z) (ideal_norm_ideal_iff_lem.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun y => convexMeasureDef_652 1 p₀ p (c ∘ Φ ∘ c₀.symm) y * ρ⁻¹) (c₀ z)
    ((ideal_norm_ideal_iff_lem.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero abelianHeightsDef_526)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  refine Eq.trans ?_ (polynomial_rings_prop_of_matrix_det_lem_6 o cl polynomial_rings_prop_lem_664 a b r1 (Q₀ z) (Q z))
  unfold convexMeasureDef_870
  rw [ArtinGaloisNs94.deriv_eq_lem_220 a.2.1, c₀.left_inv a.2.1]
end ProjectiveVarieties.CoreArithmeticNs3214
