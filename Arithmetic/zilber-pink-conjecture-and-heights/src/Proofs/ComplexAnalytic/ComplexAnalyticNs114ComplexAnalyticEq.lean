import Proofs.PolynomialRings.MatrixLinearNs826Iff160

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.ComplexAnalyticNs114
open Complex Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {σ : ℂ ≃+* ℂ} {τ : ι → ι} {p p' : E}
  {F F' G G' : E → ℂ} {x : ι}

theorem complex_analytic_eq_lem_602 (w : List ι) : idealSubmoduleDef V (x :: w) F = val_iff_lem_160 V x (idealSubmoduleDef V w F) := rfl
theorem complex_analytic_eq_lem_302 (w : List ι) : idealSubmoduleDef V (w ++ [x]) F = idealSubmoduleDef V w (val_iff_lem_160 V x F) := List.foldr_append
theorem deriv_eq_lem_52 (h : F =ᶠ[𝓝 p] G) : val_iff_lem_160 V x F =ᶠ[𝓝 p] val_iff_lem_160 V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => congrArg (· (V x q)) e
theorem abs_eq_zero_lem_430 (h : F =ᶠ[𝓝 p] G) (w : List ι) : idealSubmoduleDef V w F =ᶠ[𝓝 p] idealSubmoduleDef V w G := by
  induction w with
  | nil => exact h
  | cons x w ih => exact deriv_eq_lem_52 ih
theorem polynomial_rings_eq_zero_lem_504 (a : ℂ) : val_iff_lem_160 V x (fun _ => a) = 0 := funext fun q => by simp [val_iff_lem_160]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_288 (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ F q ∧ DifferentiableAt ℂ G q :=
  (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun _ a => ⟨a.1.differentiableAt, a.2.differentiableAt⟩
theorem matrix_eq_lem_1552 (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : val_iff_lem_160 V x (F + G) =ᶠ[𝓝 p] val_iff_lem_160 V x F + val_iff_lem_160 V x G :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_288 h k).mono fun q a => congrArg (· (V x q)) (fderiv_add a.1 a.2)
theorem core_arithmetic_eq_of_matrix_lem_830 : val_iff_lem_160 V x (-F) = -val_iff_lem_160 V x F := funext fun q => congrArg (· (V x q)) (fderiv_neg (𝕜 := ℂ) (f := F) (x := q))
theorem witt_subspace_ne_zero_lem_262 (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : val_iff_lem_160 V x (F * G) =ᶠ[𝓝 p] F * val_iff_lem_160 V x G + G * val_iff_lem_160 V x F :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_288 h k).mono fun q a => congrArg (· (V x q)) (fderiv_mul a.1 a.2)
theorem complex_analytic_eq_lem_872 (h : AnalyticAt ℂ F p) (n : F p ≠ 0) : val_iff_lem_160 V x F⁻¹ =ᶠ[𝓝 p] -(F⁻¹ * F⁻¹ * val_iff_lem_160 V x F) := by
  have e := h.continuousAt.eventually_ne n
  have o : F * F⁻¹ =ᶠ[𝓝 p] fun _ => 1 := e.mono fun q a => mul_inv_cancel₀ a
  filter_upwards [e, (witt_subspace_ne_zero_lem_262 (V := V) (x := x) h (h.inv n)).symm.trans (deriv_eq_lem_52 o)] with q a b
  rw [polynomial_rings_eq_zero_lem_504] at b
  have b : F q * val_iff_lem_160 V x F⁻¹ q + (F q)⁻¹ * val_iff_lem_160 V x F q = 0 := b
  show _ = -((F q)⁻¹ * (F q)⁻¹ * val_iff_lem_160 V x F q)
  linear_combination (F q)⁻¹ * b - val_iff_lem_160 V x F⁻¹ q * mul_inv_cancel₀ a
theorem ComplexAnalyticNs134.val (h : ComplexAnalyticNs134 V σ τ p p' F F') : σ (F p) = F' p' := h.2.2 []
theorem ComplexAnalyticNs134.congr (h : ComplexAnalyticNs134 V σ τ p p' F F') (a : F =ᶠ[𝓝 p] G) (b : F' =ᶠ[𝓝 p'] G') : ComplexAnalyticNs134 V σ τ p p' G G' :=
  ⟨h.1.congr a, h.2.1.congr b, fun w => by rw [← (abs_eq_zero_lem_430 a w).eq_of_nhds, ← (abs_eq_zero_lem_430 b _).eq_of_nhds, h.2.2]⟩

variable [FiniteDimensional ℂ E] (matrix_linear_eq_lem_6810 : ∀ x p, AnalyticAt ℂ (V x) p)
include matrix_linear_eq_lem_6810
theorem cont_deriv_eq_lem_8 (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (val_iff_lem_160 V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv (matrix_linear_eq_lem_6810 x p)
theorem abs_mem_lem_162 (h : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (idealSubmoduleDef V w F) p := by
  induction w with
  | nil => exact h
  | cons x w ih => exact cont_deriv_eq_lem_8 matrix_linear_eq_lem_6810 ih
theorem ComplexAnalyticNs134.val_iff_lem_160 (h : ComplexAnalyticNs134 V σ τ p p' F F') (x : ι) : ComplexAnalyticNs134 V σ τ p p' (val_iff_lem_160 V x F) (val_iff_lem_160 V (τ x) F') :=
  ⟨cont_deriv_eq_lem_8 matrix_linear_eq_lem_6810 h.1, cont_deriv_eq_lem_8 matrix_linear_eq_lem_6810 h.2.1, fun w => by rw [← complex_analytic_eq_lem_302, ← complex_analytic_eq_lem_302, h.2.2, List.map_append]; rfl⟩
omit matrix_linear_eq_lem_6810 in
theorem complex_analytic_mem_lem_78 (T : Set ((E → ℂ) × (E → ℂ))) (h : ∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
    ∀ x, ∃ b ∈ Subring.closure T, val_iff_lem_160 V x a.1 =ᶠ[𝓝 p] b.1 ∧ val_iff_lem_160 V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ a ∈ Subring.closure T, ComplexAnalyticNs134 V σ τ p p' a.1 a.2 := by
  have k : ∀ a ∈ Subring.closure T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
      ∀ x, ∃ b ∈ Subring.closure T, val_iff_lem_160 V x a.1 =ᶠ[𝓝 p] b.1 ∧ val_iff_lem_160 V (τ x) a.2 =ᶠ[𝓝 p'] b.2 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨analyticAt_const, analyticAt_const, map_zero σ, fun x =>
        ⟨0, zero_mem _, .of_eq (polynomial_rings_eq_zero_lem_504 0), .of_eq (polynomial_rings_eq_zero_lem_504 0)⟩⟩
    | one => exact ⟨analyticAt_const, analyticAt_const, map_one σ, fun x =>
        ⟨0, zero_mem _, .of_eq (polynomial_rings_eq_zero_lem_504 1), .of_eq (polynomial_rings_eq_zero_lem_504 1)⟩⟩
    | add a b _ _ u v =>
      refine ⟨u.1.add v.1, u.2.1.add v.2.1, (map_add σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨c + d, add_mem c0 d0, (matrix_eq_lem_1552 u.1 v.1).trans (c1.add d1), (matrix_eq_lem_1552 u.2.1 v.2.1).trans (c2.add d2)⟩
    | neg a _ u =>
      refine ⟨u.1.neg, u.2.1.neg, (map_neg σ _).trans (congrArg _ u.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      exact ⟨-c, neg_mem c0, (EventuallyEq.of_eq core_arithmetic_eq_of_matrix_lem_830).trans c1.neg, (EventuallyEq.of_eq core_arithmetic_eq_of_matrix_lem_830).trans c2.neg⟩
    | mul a b a0 matrix_linear_eq_lem_4104 u v =>
      refine ⟨u.1.mul v.1, u.2.1.mul v.2.1, (map_mul σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨a * d + b * c, add_mem (mul_mem a0 d0) (mul_mem matrix_linear_eq_lem_4104 c0),
        (witt_subspace_ne_zero_lem_262 u.1 v.1).trans ((EventuallyEq.rfl.mul d1).add (EventuallyEq.rfl.mul c1)),
        (witt_subspace_ne_zero_lem_262 u.2.1 v.2.1).trans ((EventuallyEq.rfl.mul d2).add (EventuallyEq.rfl.mul c2))⟩
  refine fun a ha => ⟨(k a ha).1, (k a ha).2.1, fun w => ?_⟩
  have : ∃ b ∈ Subring.closure T, idealSubmoduleDef V w a.1 =ᶠ[𝓝 p] b.1 ∧ idealSubmoduleDef V (w.map τ) a.2 =ᶠ[𝓝 p'] b.2 := by
    induction w with
    | nil => exact ⟨a, ha, .rfl, .rfl⟩
    | cons x w ih =>
      obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ih
      obtain ⟨c, c0, c1, c2⟩ := (k b matrix_linear_eq_lem_4104).2.2.2 x
      exact ⟨c, c0, (deriv_eq_lem_52 mvpoly_poly_eq_lem_1986).trans c1, (deriv_eq_lem_52 polynomial_rings_eq_lem_4406).trans c2⟩
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := this
  rw [mvpoly_poly_eq_lem_1986.eq_of_nhds, polynomial_rings_eq_lem_4406.eq_of_nhds, (k b matrix_linear_eq_lem_4104).2.2.1]
theorem matrix_linear_eventually_lem_2 (a : (E → ℂ) × (E → ℂ)) (h1 : AnalyticAt ℂ a.1 p) (h2 : AnalyticAt ℂ a.2 p') (h3 : σ (a.1 p) = a.2 p')
    (h : ∀ x, ∃ b ∈ Subring.closure (insert a {a | ComplexAnalyticNs134 V σ τ p p' a.1 a.2}),
      val_iff_lem_160 V x a.1 =ᶠ[𝓝 p] b.1 ∧ val_iff_lem_160 V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ b ∈ Subring.closure (insert a {a | ComplexAnalyticNs134 V σ τ p p' a.1 a.2}), ComplexAnalyticNs134 V σ τ p p' b.1 b.2 :=
  complex_analytic_mem_lem_78 _ (by
    rintro b (rfl | hb)
    · exact ⟨h1, h2, h3, h⟩
    · exact ⟨hb.1, hb.2.1, ComplexAnalyticNs134.val hb, fun x => ⟨(_, _), Subring.subset_closure (Or.inr (ComplexAnalyticNs134.val_iff_lem_160 matrix_linear_eq_lem_6810 hb x)), .rfl, .rfl⟩⟩)
theorem const (a : ℂ) : ∀ b ∈ Subring.closure (insert ((fun _ => a : E → ℂ), (fun _ => σ a : E → ℂ))
    {a | ComplexAnalyticNs134 V σ τ p p' a.1 a.2}), ComplexAnalyticNs134 V σ τ p p' b.1 b.2 :=
  matrix_linear_eventually_lem_2 matrix_linear_eq_lem_6810 _ analyticAt_const analyticAt_const rfl fun _ => ⟨0, zero_mem _, .of_eq (polynomial_rings_eq_zero_lem_504 _), .of_eq (polynomial_rings_eq_zero_lem_504 _)⟩
theorem ComplexAnalyticNs134.core_arithmetic_eq_lem_90 (h : ComplexAnalyticNs134 V σ τ p p' F F') (n : F p ≠ 0) : ComplexAnalyticNs134 V σ τ p p' F⁻¹ F'⁻¹ :=
  have n' : F' p' ≠ 0 := ComplexAnalyticNs134.val h ▸ (map_ne_zero σ).2 n
  have m := Subring.subset_closure (Set.mem_insert (F⁻¹, F'⁻¹) {a : (E → ℂ) × (E → ℂ) | ComplexAnalyticNs134 V σ τ p p' a.1 a.2})
  matrix_linear_eventually_lem_2 matrix_linear_eq_lem_6810 (F⁻¹, F'⁻¹) (h.1.inv n) (h.2.1.inv n') ((map_inv₀ σ _).trans (congrArg _ (ComplexAnalyticNs134.val h))) (fun x =>
    ⟨-((F⁻¹, F'⁻¹) * (F⁻¹, F'⁻¹) * (_, _)), neg_mem (mul_mem (mul_mem m m) (Subring.subset_closure (Or.inr (ComplexAnalyticNs134.val_iff_lem_160 matrix_linear_eq_lem_6810 h x)))),
      complex_analytic_eq_lem_872 h.1 n, complex_analytic_eq_lem_872 h.2.1 n'⟩) _ m

omit matrix_linear_eq_lem_6810 in
theorem poly_eq_lem_2 (h : AnalyticAt ℂ F p) (z : ∀ w : List E, idealSubmoduleDef (fun v _ => v) w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p abelianHeightsDef_526] with q hq
  have l : ∀ t : ℂ, HasDerivAt (fun t : ℂ => p + t • (q - p)) (q - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have convexMeasureDef_642 : Tendsto (fun t : ℂ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by simpa using (l 0).continuousAt.tendsto
  have a : AnalyticOnNhd ℂ (fun t : ℂ => F (p + t • (q - p))) (Metric.closedBall 0 1) := fun t ht =>
    (hr _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 ht)).trans_lt
        (mem_ball_iff_norm.1 hq))).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have it : ∀ k, iteratedDeriv k (fun t : ℂ => F (p + t • (q - p))) =ᶠ[𝓝 0]
      fun t => idealSubmoduleDef (fun v _ => v) (List.replicate k (q - p)) F (p + t • (q - p)) := fun k => by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans ((convexMeasureDef_642.eventually (abs_mem_lem_162 (fun _ _ => analyticAt_const) h _).eventually_analyticAt).mono
        fun t ht => (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (l t)).deriv)
  have a0 := a 0 (Metric.mem_closedBall_self zero_le_one)
  have := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
    (Metric.mem_closedBall_self zero_le_one) (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a0).2 fun k _ => by
        rw [(it k).eq_of_nhds, zero_smul, add_zero, z])) (mem_closedBall_zero_iff.2 norm_one.le)
  simpa using this
theorem matrix_det_eq_lem_252 (s : Function.Surjective fun x => V x p) (h : AnalyticAt ℂ F p) (z : ∀ w, idealSubmoduleDef V w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  have := FiniteDimensional.complete ℂ E
  let b := Module.finBasis ℂ E
  choose X hX using fun i => s (b i)
  let M : E → E →L[ℂ] E := fun q => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (V (X i) q)
  have CombinatoricsGraphNs820 : ∀ q v, M q v = ∑ i, b.repr v i • V (X i) q := fun q v => by simp [M]
  have MatrixLinearNs328 : M p = 1 := ContinuousLinearMap.ext fun v => by
    rw [CombinatoricsGraphNs820]
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (hX i)).trans (b.sum_repr v)
  have CoreArithmeticNs740 : AnalyticAt ℂ M p := Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ E E (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _).comp (matrix_linear_eq_lem_6810 _ p)
  have Mi : AnalyticAt ℂ (fun q => Ring.inverse (M q)) p := (analyticAt_inverse (1 : (E →L[ℂ] E)ˣ)).comp_of_eq CoreArithmeticNs740 MatrixLinearNs328
  have PolynomialRingsNs654 : ∀ᶠ q in 𝓝 p, IsUnit (M q) := CoreArithmeticNs740.continuousAt.eventually (Units.isOpen.mem_nhds (MatrixLinearNs328 ▸ isUnit_one))
  have m := fun (u : E → ℂ) w (a : AnalyticAt ℂ u p) => Subring.subset_closure (s := {a : (E → ℂ) × (E → ℂ) |
    a.1 = 0 ∧ ∃ u w, AnalyticAt ℂ u p ∧ a.2 = u * idealSubmoduleDef V w F}) (a := (0, u * idealSubmoduleDef V w F)) ⟨rfl, u, w, a, rfl⟩
  have k := complex_analytic_mem_lem_78 (V := fun (v : E) (_ : E) => v) (σ := .refl ℂ) (τ := id) (p := p) (p' := p) _ (by
    rintro ⟨_, _⟩ ⟨rfl, u, w, a, rfl⟩
    have j := abs_mem_lem_162 matrix_linear_eq_lem_6810 h w
    refine ⟨analyticAt_const, a.mul j, ((congrArg (u p * ·) (z w)).trans (mul_zero _)).symm, fun v => ⟨_, add_mem
      (sum_mem fun i (_ : i ∈ Finset.univ) => m (u * fun q => b.repr (Ring.inverse (M q) v) i) (X i :: w) (a.mul
        ((((LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℂ E v)).analyticAt _).comp Mi)))
      (m _ w (cont_deriv_eq_lem_8 (V := fun (v : E) (_ : E) => v) (x := v) (fun _ _ => analyticAt_const) a)),
      .of_eq ((polynomial_rings_eq_zero_lem_504 0).trans (by simp [Prod.fst_sum])), (witt_subspace_ne_zero_lem_262 a j).trans (PolynomialRingsNs654.mono fun q hq => ?_)⟩⟩
    have e : v = ∑ i, b.repr (Ring.inverse (M q) v) i • V (X i) q :=
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq) v).symm.trans (CombinatoricsGraphNs820 q _)
    have e' := congrArg (fderiv ℂ (idealSubmoduleDef V w F) q) e
    simp only [map_sum, map_smul, smul_eq_mul] at e'
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, complex_analytic_eq_lem_602, val_iff_lem_160, id, e',
      Finset.mul_sum, mul_assoc, mul_comm (idealSubmoduleDef V w F q)]) _ (m 1 [] analyticAt_const)
  refine poly_eq_lem_2 h fun w => ?_
  have e := k.2.2 w
  rw [List.map_id, show (1 : E → ℂ) * idealSubmoduleDef V [] F = F from one_mul F] at e
  rw [← e]
  have : idealSubmoduleDef (fun (v : E) (_ : E) => v) w 0 = 0 := by
    clear e
    induction w with
    | nil => rfl
    | cons x w ih => rw [complex_analytic_eq_lem_602, ih]; exact polynomial_rings_eq_zero_lem_504 0
  exact congrFun this p
theorem ComplexAnalyticNs134.mvpoly_poly_eq_lem_20 (h : ComplexAnalyticNs134 V σ τ p p' F F') (s : Function.Surjective fun x => V (τ x) p') (z : F =ᶠ[𝓝 p] 0) : F' =ᶠ[𝓝 p'] 0 :=
  matrix_det_eq_lem_252 (V := fun x => V (τ x)) (fun _ => matrix_linear_eq_lem_6810 _) s h.2.1 fun w => by
    have : idealSubmoduleDef V w 0 = 0 := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [complex_analytic_eq_lem_602, ih]; exact polynomial_rings_eq_zero_lem_504 0
    have e := h.2.2 w
    rw [(abs_eq_zero_lem_430 z w).eq_of_nhds, this] at e
    exact (congrFun (List.foldr_map (f := τ) (g := MatrixLinearNs826.val_iff_lem_160 V) (l := w) (init := F')) p').symm.trans (e.symm.trans (map_zero σ))
theorem pull {Φ : E → E} (a : AnalyticAt ℂ Φ p) (e : Φ p = p') (h : ∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q))
    (f : AnalyticAt ℂ F p') : ComplexAnalyticNs134 V (.refl ℂ) τ p p' (F ∘ Φ) F :=
  complex_analytic_mem_lem_78 {a | AnalyticAt ℂ a.2 p' ∧ a.1 = a.2 ∘ Φ} (by
    rintro ⟨H, G⟩ ⟨g, r⟩
    obtain rfl : H = G ∘ Φ := r
    refine ⟨g.comp_of_eq a e, g, congrArg G e, fun x => ⟨(_, _), Subring.subset_closure ⟨cont_deriv_eq_lem_8 matrix_linear_eq_lem_6810 g, rfl⟩, ?_, .rfl⟩⟩
    filter_upwards [h x, a.eventually_analyticAt, (e ▸ a.continuousAt.tendsto).eventually g.eventually_analyticAt] with q u v w
    exact (DFunLike.congr_fun (fderiv_comp q w.differentiableAt v.differentiableAt) _).trans (congrArg (fderiv ℂ G (Φ q)) u))
    (F ∘ Φ, F) (Subring.subset_closure ⟨f, rfl⟩)

omit matrix_linear_eq_lem_6810 in
theorem complex_analytic_eq_lem_96 : IsSurjIffPred6 := fun _ _ _ _ _ _ matrix_linear_eq_lem_6810 _ _ _ _ =>
  ⟨⟨_, fun a => ⟨const matrix_linear_eq_lem_6810 0 a, fun h => Subring.subset_closure (Or.inr h)⟩⟩,
    fun a => const matrix_linear_eq_lem_6810 a _ (Subring.subset_closure (Or.inl rfl)),
    fun _ _ h => ⟨ComplexAnalyticNs134.val_iff_lem_160 matrix_linear_eq_lem_6810 h, ComplexAnalyticNs134.core_arithmetic_eq_lem_90 matrix_linear_eq_lem_6810 h, fun _ _ => ComplexAnalyticNs134.congr h, ComplexAnalyticNs134.mvpoly_poly_eq_lem_20 matrix_linear_eq_lem_6810 h⟩,
    fun T h a ha => complex_analytic_mem_lem_78 T h a (Subring.subset_closure ha), fun _ a e h _ => pull matrix_linear_eq_lem_6810 a e h⟩

end PureShimura.MatrixLinearNs826.ComplexAnalyticNs114
