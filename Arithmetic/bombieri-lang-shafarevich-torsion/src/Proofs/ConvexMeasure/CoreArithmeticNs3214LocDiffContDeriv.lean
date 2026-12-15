import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.PolynomialRingsNs120AlgPolyAbsEq

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory Polynomial
open UniformSpace hiding ball
open scoped ContDiff InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs120
section loc
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem diff_cont_deriv_eventually_lem {f g : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) (k : Fin n) : polynomialRingsDef_2 k (fun z => f z - g z) y = polynomialRingsDef_2 k f y - polynomialRingsDef_2 k g y := by
  rw [polynomialRingsDef_2, polynomialRingsDef_2, polynomialRingsDef_2, fderiv_fun_sub p q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  module
theorem deriv_eq_zero_of_diff_lem_10 (B : V →L[ℂ] V) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, B (f x) = 0) (k : Fin n) : B (polynomialRingsDef_2 k f y) = 0 := by
  have e : ∀ v, B (fderiv ℝ f y v) = 0 := deriv_eq_zero_of_diff_lem_2 B p z
  rw [polynomialRingsDef_2, map_smul, map_add, map_smul, e, e, smul_zero, add_zero, smul_zero]
variable [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V}
theorem matrix_linear_le_lem_378 (coreArithmeticDef_2204 : IsSumEqZeroPred20) (k l : Fin n) (v : V) : G.b l (G.b' k v) + G.b' k (G.b l v) = if l = k then v else 0 := by
  have h := DFunLike.congr_fun ((coreArithmeticDef_2204 n V G).1 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 l)) (Pi.single k 1)).2.1 v
  have e : (1 / 2 : ℂ) * (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 l) (Pi.single k 1 : E n) + I * val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 l) (I • (Pi.single k 1 : E n))) = if l = k then 1 else 0 := by
    show (1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single k 1 : E n) l) + I * starRingEnd ℂ (I * (Pi.single k 1 : E n) l)) = _
    rw [Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I, mul_neg, I_mul_I]
      norm_num
    · rw [mul_zero, map_zero, mul_zero, add_zero, mul_zero]
  rw [e] at h
  refine h.trans ?_
  show (if l = k then (1 : ℂ) else 0) • v = _
  rw [ite_smul, one_smul, zero_smul]
theorem convex_measure_eq_of_diff_lem_40 (coreArithmeticDef_2204 : IsSumEqZeroPred20) {f : E n → V} {y : E n} (p : DifferentiableAt ℝ f y) (z : ∀ᶠ x in 𝓝 y, ∀ j, G.b' j (f x) = 0) (k : Fin n) : G.b' k (G.matrixLinearDef_544 f y) = polynomialRingsDef_2 k f y := by
  have e : ∀ l, G.b' k (G.b l (polynomialRingsDef_2 l f y)) = if l = k then polynomialRingsDef_2 l f y else 0 := fun l => by
    have := matrix_linear_le_lem_378 (G := G) coreArithmeticDef_2204 k l (polynomialRingsDef_2 l f y)
    rwa [deriv_eq_zero_of_diff_lem_10 (G.b' k) p (z.mono fun _ h => h k), map_zero, zero_add] at this
  rw [ConvexMeasureNs1070.matrixLinearDef_544, map_sum, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
variable {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z)
def convexMeasureDef_866 (x : Z.M) : K.S →ₗ[ℂ] V := LinearMap.proj (R := ℂ) (φ := fun _ => V) x ∘ₗ K.ι
def convexMeasureDef_652 (c : ComplexAnalyticNs64 n Z.M) (y : E n) : K.S →ₗ[ℂ] V := (G.Γ (toP c y) : V →ₗ[ℂ] V) ∘ₗ convexMeasureDef_866 K (c.symm y)
variable (H : CoreArithmeticNs2628)
include H
theorem arithmeticAction (s : K.S) : K.ι (K.P.N s) = (fun x => G.N (K.ι s x)) ∧ K.ι (K.P.h s) = fun x => G.h (K.ι s x) :=
  ⟨funext ((H.CoreArithmeticNs2762 n V G Z K).1 (fun _ => G.N) ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ List.mem_cons_self) s),
    funext ((H.CoreArithmeticNs2762 n V G Z K).1 (fun _ => G.h) ((H.MatrixLinearNs238 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) s)⟩
theorem matrix_linear_le_lem_2338 (s : K.S) {c : ComplexAnalyticNs64 n Z.M} (h : IsDiffMemPred c) {y : E n} (m : y ∈ c.target) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c h).1 y m).1
theorem core_arithmetic_eq_lem_18274 (s : K.S) {c : ComplexAnalyticNs64 n Z.M} (h : IsDiffMemPred c) {y : E n} (m : y ∈ c.target) (j : Fin n) : G.b' j (G.rep (K.ι (card_abs_prod_le_lem n 0 (K.P.N - K.P.h) s)) c y) = 0 := by
  obtain ⟨d1, -, d2, -⟩ := (H.MatrixLinearNs238 n V G Z).2.1 c ((H.D1 n Z).1 c h).1 y m
  have d3 := ((H.MatrixLinearNs238 n V G Z).2.2.1 c h y m).2.2.1
  have e : G.rep (K.ι (card_abs_prod_le_lem n 0 (K.P.N - K.P.h) s)) c y = card_abs_prod_le_lem n 0 (G.N - G.h) (G.rep (K.ι s) c y) := (poly_abs_eq_lem_4 (convexMeasureDef_652 K c y) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => by
    have a1 : G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) := by rw [(arithmeticAction K H s).1, (d1 fun _ => G.N).2.1 (K.ι s), d3]
    have a2 : G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by rw [(arithmeticAction K H s).2, (d1 fun _ => G.h).2.1 (K.ι s), d2]
    exact (map_sub (convexMeasureDef_652 K c y) (K.P.N s) (K.P.h s)).trans (congrArg₂ (· - ·) a1 a2 :)) (Lagrange.basis (Finset.range (n + 1)) (coreArithmeticDef_22 n) 0) s :)
  rw [e]
  refine ((H.CombinatoricsGraphNs1000 n V G).2.2.1 _).1 ?_ j
  have := ((H.A1 _ n (G.N - G.h)).2.2.1 (H.CombinatoricsGraphNs1000 n V G).1).1 0 0
  rw [if_pos rfl] at this
  exact (DFunLike.congr_fun this (G.rep (K.ι s) c y) :)
theorem shift (s : K.S) : K.P.IsPolynomialRingsExistsPred102 (card_abs_prod_le_lem n 0 (K.P.N - K.P.h) s) = card_abs_prod_le_lem n 1 (K.P.N - K.P.h) (K.P.IsPolynomialRingsExistsPred102 s) := by
  obtain ⟨-, -, -, -, -, -, -, -, abelianHeightsDef_260, -, complexAnalyticDef_38, -⟩ := H.WittSubspaceNs1172 K.S K.P ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1.1
  have g : IsTensorLiouvilleEqZeroPred2 n (matrix_linear_eq_lem_166 (K.P.N - K.P.h)) := (cont_eq_lem_392 _ _).trans (LinearMap.ext fun s => K.inj (funext fun x => by
    have := poly_abs_eq_lem_4 (convexMeasureDef_866 K x) (X := K.P.N - K.P.h) (Y := G.N - G.h) (fun s => (map_sub (convexMeasureDef_866 K x) (K.P.N s) (K.P.h s)).trans
      (congrArg₂ (· - ·) (congrFun (arithmeticAction K H s).1 x) (congrFun (arithmeticAction K H s).2 x) :)) (Lagrange.nodal (Finset.range (n + 1)) (coreArithmeticDef_22 n)) s
    rw [show aeval (G.N - G.h) (Lagrange.nodal (Finset.range (n + 1)) (coreArithmeticDef_22 n)) = 0 from (H.CombinatoricsGraphNs1000 n V G).1] at this
    exact this.trans (congrFun (map_zero K.ι) x).symm))
  have w : ConvexMeasureNs1494 (matrix_linear_eq_lem_166 (K.P.N - K.P.h)) K.P.IsPolynomialRingsExistsPred102 (-2) := by
    show (matrix_linear_eq_lem_166 K.P.N - matrix_linear_eq_lem_166 K.P.h) * K.P.IsPolynomialRingsExistsPred102 - K.P.IsPolynomialRingsExistsPred102 * (matrix_linear_eq_lem_166 K.P.N - matrix_linear_eq_lem_166 K.P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, show matrix_linear_eq_lem_166 K.P.N * K.P.IsPolynomialRingsExistsPred102 - K.P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 K.P.N = _ from abelianHeightsDef_260, show matrix_linear_eq_lem_166 K.P.h * K.P.IsPolynomialRingsExistsPred102 - K.P.IsPolynomialRingsExistsPred102 * matrix_linear_eq_lem_166 K.P.h = _ from complexAnalyticDef_38, ← sub_smul]
    exact congrArg (· • K.P.IsPolynomialRingsExistsPred102) (by norm_num : (-1 - 1 : ℂ) = -2)
  have := ((((H.A1 _ n _).2.2.1 g).2.2.2.2.2.2.1 _ w).2.1 0).symm
  rw [card_abs_prod_le_lem, card_abs_prod_le_lem, cont_eq_lem_392, cont_eq_lem_392] at this
  exact (DFunLike.congr_fun this s :)
theorem sum_ne_zero_of_abs_lem {t : ℕ → K.S} {a : K.S} (h1 : Tendsto (fun p : ℕ × ℕ => t p.1 - t p.2) atTop (𝓝 0)) (h2 : Tendsto (fun j => K.P.IsPolynomialRingsExistsPred102 (t j) - a) atTop (𝓝 0))
    {c : ComplexAnalyticNs64 n Z.M} (h : IsDiffMemPred c) (ty : ∀ j, ∀ y ∈ c.target, ∀ k, G.b' k (G.rep (K.ι (t j)) c y) = 0) {y₀ : E n} (m : y₀ ∈ c.target) {f : E n → V}
    (hf : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y ∧ (∀ j, G.b' j (f y) = 0) ∧ G.matrixLinearDef_544 f y = G.rep (K.ι a) c y) :
    ∃ (U : Set (E n)) (F : E n → V), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ c.target ∧ ContDiffOn ℝ ∞ F U ∧ (∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U) ∧
      Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0) := by
  have ht : ∀ᶠ y in 𝓝 y₀, y ∈ c.target := c.open_target.mem_nhds m
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and ht)
  obtain ⟨R, rfl⟩ : ∃ R, r = 3 * R := ⟨r / 3, by ring⟩
  have MatrixLinearNs1918 : 0 < R := by linarith
  have s2 : closedBall y₀ (2 * R) ⊆ ball y₀ (3 * R) := closedBall_subset_ball (by linarith)
  have s1 : ball y₀ R ⊆ closedBall y₀ (2 * R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨C, -, hC⟩ := (H.ConvexMeasureNs358 n V G Z K).2.2.1 c _ ((H.D1 n Z).1 c h).1 (isCompact_closedBall y₀ (2 * R)) fun y u => (hr _ (s2 u)).2
  have IsMvpolyPolyCardExistsPred10 : ∀ (s : K.S) (g : E n → V) (M : ℝ), (∀ y ∈ ball y₀ (2 * R), ‖g y‖ ≤ M * ‖G.rep (K.ι s) c y‖) → ∫ y in ball y₀ (2 * R), ‖g y‖ ^ 2 ≤ M ^ 2 * C * ‖s‖ ^ 2 := fun s g M l => by
    have co : ContinuousOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := fun y u => ((matrix_linear_le_lem_2338 K H s h (hr _ (s2 u)).2).continuousAt.norm.pow 2).continuousWithinAt
    have i : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) (closedBall y₀ (2 * R)) := co.integrableOn_compact (isCompact_closedBall _ _)
    rw [mul_assoc]
    exact (mono measurableSet_ball (i.mono_set ball_subset_closedBall) l).trans (mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set i (.of_forall fun _ => sq_nonneg _) ball_subset_closedBall.eventuallyLE).trans (hC s).1) (sq_nonneg M))
  have cd : ∀ j, ∀ y ∈ ball y₀ (3 * R), ContDiffAt ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - f y) y := fun j y u => (matrix_linear_le_lem_2338 K H _ h (hr _ u).2).sub (hr _ u).1.1
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, M, complexAnalyticDef_128⟩ := H.E7 n V y₀ R (fun j y => G.rep (K.ι (t j)) c y - f y) MatrixLinearNs1918 (fun j y u => (cd j y u).contDiffWithinAt)
    (fun ε e => ((tendsto_norm_eq_lem_4 h1 (1 ^ 2 * C)).eventually (eventually_le_nhds e)).mono fun p l => (IsMvpolyPolyCardExistsPred10 (t p.1 - t p.2) _ 1 fun y _ => by
      rw [one_mul, sub_sub_sub_cancel_right]
      exact (congrArg norm (map_sub (convexMeasureDef_652 K c y) (t p.1) (t p.2))).ge).trans l)
    fun k => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => IsMvpolyPolyCardExistsPred10 (K.P.IsPolynomialRingsExistsPred102 (t j) - a) _ ‖G.b' k‖ fun y u => by
      have u' := s2 (ball_subset_closedBall u)
      have p := (matrix_linear_le_lem_2338 K H (t j) h (hr _ u').2).differentiableAt (by simp)
      have q := (hr _ u').1.1.differentiableAt (by simp)
      have nb : ∀ᶠ x in 𝓝 y, x ∈ ball y₀ (3 * R) := isOpen_ball.mem_nhds u'
      rw [diff_cont_deriv_eventually_lem p q, ← convex_measure_eq_of_diff_lem_40 H.ArtinGaloisNs2546 p (nb.mono fun x v => ty j x (hr _ v).2), ← convex_measure_eq_of_diff_lem_40 H.ArtinGaloisNs2546 q (nb.mono fun x v => (hr _ v).1.2.1), (hr _ u').1.2.2,
        ← ((H.CoreArithmeticNs2762 n V G Z K).2.2.2.2.2.2.2.2 c (t j) h y (hr _ u').2).1, ← map_sub]
      exact ((G.b' k).le_opNorm _).trans_eq (congrArg (‖G.b' k‖ * ‖·‖) (map_sub (convexMeasureDef_652 K c y) (K.P.IsPolynomialRingsExistsPred102 (t j)) a).symm)) (tendsto_norm_eq_lem_4 h2 _)
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have complexAnalyticDef_66 : ContDiffOn ℝ ∞ w (ball y₀ R) := (H.PolynomialRingsNs498 (E n) V w _ isOpen_ball abelianHeightsDef_260).restrict_scalars ℝ
  refine ⟨ball y₀ R, fun y => f y + w y, isOpen_ball, mem_ball_self MatrixLinearNs1918, fun y u => (hr _ (s2 (s1 u))).2,
    ContDiffOn.add (fun y u => (hr _ (s2 (s1 u))).1.1.contDiffWithinAt) complexAnalyticDef_66, fun j => ?_, by simpa only [sub_sub] using complexAnalyticDef_38⟩
  have co : ContinuousOn (fun y => G.rep (K.ι (t j)) c y - f y) (closedBall y₀ (2 * R)) := fun y u => (cd j y (s2 u)).continuousAt.continuousWithinAt
  simp only [← sub_sub]
  exact integrable_norm_eq_of_cont_compact_lem (isCompact_closedBall _ _) isOpen_ball s1 co complexAnalyticDef_66.continuousOn complexAnalyticDef_128
theorem abs_exists_lem_108 {t : ℕ → K.S} {c : ComplexAnalyticNs64 n Z.M} (h : IsDiffMemPred c) {U A : Set (E n)} {F : E n → V} {χ : E n → ℝ} (o : IsOpen U) (s1 : A ⊆ U) (s2 : U ⊆ c.target) (core_arithmetic_eq_lem_17954 : ConvexMeasureNs42 A χ)
    (d : ContDiffOn ℝ ∞ F U) (i : ∀ j, IntegrableOn (fun y => ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) U)
    (l : Tendsto (fun j => ∫ y in U, ‖G.rep (K.ι (t j)) c y - F y‖ ^ 2) atTop (𝓝 0)) : ∃ (τ : ℕ → K.S) (s : K.S), Tendsto τ atTop (𝓝 s) ∧
      ∀ j x, K.ι (τ j) x = c.source.indicator (fun x => χ (c x)) x • K.ι (t j) x := by
  have sc := ((H.D1 n Z).1 c h).1
  have core_arithmetic_eq_lem_17194 : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ConvexMeasureNs42 A fun y => χ y • g y := fun g u =>
    (H.CoreArithmeticNs3312.2 n V A U g core_arithmetic_eq_lem_17954.1 o s1 u).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) χ core_arithmetic_eq_lem_17954
  have ex : ∀ g : E n → V, ContDiffOn ℝ ∞ g U → ∃ s, K.ι s = G.ext c fun y => χ y • g y := fun g u =>
    (K.range _).2 ((H.D2 n V G Z).2.2.2 c A _ sc (s1.trans s2) (core_arithmetic_eq_lem_17194 g u)).1
  have sum_eq_lem_1946 : ∀ j, ContDiffOn ℝ ∞ (fun y => G.rep (K.ι (t j)) c y - F y) U := fun j => ContDiffOn.sub (fun y u => (matrix_linear_le_lem_2338 K H _ h (s2 u)).contDiffWithinAt) d
  obtain ⟨s, hs⟩ := ex F d
  choose τ hτ using fun j => ex _ (sum_eq_lem_1946 j)
  obtain ⟨C, -, hC⟩ := (H.ConvexMeasureNs358 n V G Z K).2.2.1 c A sc core_arithmetic_eq_lem_17954.1 (s1.trans s2)
  have z : Tendsto τ atTop (𝓝 0) := squeeze_zero_norm (fun j => (hC (τ j)).2 _ (core_arithmetic_eq_lem_17194 _ (sum_eq_lem_1946 j)) (hτ j)) (core_arithmetic_prop_lem_2 core_arithmetic_eq_lem_17954.1 o s1 core_arithmetic_eq_lem_17954.2.1.continuous core_arithmetic_eq_lem_17954.2.2 i l C)
  refine ⟨fun j => τ j + s, s, by simpa only [zero_add] using z.add_const s, fun j x => ?_⟩
  show K.ι (τ j + s) x = _
  rw [map_add, Pi.add_apply, hτ, hs, ConvexMeasureNs1070.ext, ConvexMeasureNs1070.ext]
  by_cases u : x ∈ c.source
  · rw [Set.indicator_of_mem u, Set.indicator_of_mem u, Set.indicator_of_mem u, ← map_add, ← smul_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower,
      ← (((H.D2 n V G Z).1 (K.ι (t j)) x).2 c sc u).1]
  · rw [Set.indicator_of_notMem u, Set.indicator_of_notMem u, Set.indicator_of_notMem u, add_zero, zero_smul]
end loc
end PolynomialRingsNs120
open PolynomialRingsNs120

theorem polynomial_rings_eq_lem_3228 : CoreArithmeticNs2628 → Regular2 := fun H n V _ _ _ G Z K u a ⟨s, l1, sqrtNormIntegralDef⟩ e1 e2 hl => by
  have t1 : Tendsto (fun j => ((card_abs_prod_le_lem n 0 (K.P.N - K.P.h) (s j) : K.S) : Completion K.S)) atTop (𝓝 u) := tendsto_eq_lem_400 _ l1 e1
  have t2 : Tendsto (fun j => K.P.IsPolynomialRingsExistsPred102 (card_abs_prod_le_lem n 0 (K.P.N - K.P.h) (s j))) atTop (𝓝 a) := by
    have := ((card_abs_prod_le_lem n 1 (K.P.N - K.P.h)).continuous.tendsto a).comp (tendsto_eq_lem_376 sqrtNormIntegralDef)
    rw [e2] at this
    exact this.congr fun j => (shift K H (s j)).symm
  choose c f h m hf using hl
  choose U F o m' artin_galois_le_lem_2234 d i l using fun x => sum_ne_zero_of_abs_lem K H (tendsto_norm_eq_lem_2 t1) (tendsto_sub_nhds_zero_iff.2 t2) (h x) (fun j y v k => core_arithmetic_eq_lem_18274 K H (s j) (h x) v k) ((c x).map_source (m x)) (hf x)
  obtain ⟨r, x, A, χ, p, q⟩ := H.CoreArithmeticNs3312.1 n Z c U fun x => ⟨h x, m x, (o x).mem_nhds (m' x)⟩
  choose τ w z e using fun k => abs_exists_lem_108 K H (h (x k)) (χ := fun y => χ k y ^ 2) (o _) (q k) (artin_galois_le_lem_2234 _)
    ⟨(p.test k).1, (p.test k).2.1.pow 2, fun y v => (congrArg (· ^ 2) ((p.test k).2.2 y v)).trans (zero_pow two_ne_zero)⟩ (d _) (i _) (l _)
  have matrix_linear_le_lem_2088 : Tendsto (fun j => card_abs_prod_le_lem n 0 (K.P.N - K.P.h) (s j)) atTop (𝓝 (∑ k, w k)) := (integrable_measurable_tendsto_le_lem z).congr fun j => K.inj (funext fun y => by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun k _ => e k j y, ← Finset.sum_smul, p.sum y, one_smul])
  exact ⟨_, tendsto_nhds_unique (((Completion.continuous_coe K.S).tendsto _).comp matrix_linear_le_lem_2088) t1, tendsto_eq_lem_112 (H.WittSubspaceNs1172 K.S K.P ((H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K).1.1).1.adj matrix_linear_le_lem_2088 t2⟩
end ProjectiveVarieties.CoreArithmeticNs3214
