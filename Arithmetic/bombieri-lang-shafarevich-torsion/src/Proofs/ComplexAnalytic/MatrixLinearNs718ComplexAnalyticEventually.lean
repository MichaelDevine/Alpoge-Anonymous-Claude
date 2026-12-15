import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.PolynomialRings.MatrixLinearNs1492MvpolyPolyStruct288
import Proofs.PolynomialRings.KPolynomialRingsEqPart4
import Proofs.ComplexAnalytic.KClosedAbsExists
import Proofs.PolynomialRings.KPolyNatDeg

open MvPolynomial CoreArithmeticNs1168.K Filter Topology
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι κ : Type}
  [Fintype ι] [Fintype κ] {U : Set E} {f : E → ι → ℂ}

theorem complex_analytic_eventually_of_finrank_diff_lem (hκ : Fintype.card κ ≤ Module.finrank ℂ E) {u : E} (wittSubspaceDef_592 : ∀ᶠ w in 𝓝 u, w ∈ U) (polynomial_rings_le_lem_80 : AnalyticAt ℂ f u)
    (core_arithmetic_eq_lem_19028 : Function.Injective (fderiv ℂ f u))
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (f u))) (hq' : fderiv ℂ q (Ψ (f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (f u)))
    (h₁ : ∀ z ∈ f '' U, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (f u), z ∈ f '' U → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (f u)), q p = 0 → ∃ z ∈ f '' U, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have h_step_hyp_36856 : AnalyticAt ℂ (fun w => Ψ (f w)) u := hΨ.comp polynomial_rings_le_lem_80
  have h_step_hyp_39186 := h_step_hyp_36856.hasStrictFDerivAt
  generalize fderiv ℂ (fun w => Ψ (f w)) u = Γ' at h_step_hyp_39186
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp u h_step_hyp_39186.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) u).congr_of_eventuallyEq (wittSubspaceDef_592.mono fun w hw => h₁ _ ⟨_, hw, rfl⟩))
  have e2 := (hΦ.hasFDerivAt.comp u h_step_hyp_39186.hasFDerivAt).unique (polynomial_rings_le_lem_80.differentiableAt.hasFDerivAt.congr_of_eventuallyEq (by
    filter_upwards [wittSubspaceDef_592, polynomial_rings_le_lem_80.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have k : Γ' t = (0, (Γ' t).2) := Prod.ext e rfl
    have linear_recurrence_eq_lem_486 := DFunLike.congr_fun e1 t
    rw [ContinuousLinearMap.comp_apply, k, lin] at linear_recurrence_eq_lem_486
    rw [(mul_eq_zero.1 linear_recurrence_eq_lem_486).resolve_right hq'] at k
    have linear_recurrence_eq_lem_500 := DFunLike.congr_fun e2 t
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at linear_recurrence_eq_lem_500
    exact core_arithmetic_eq_lem_19028 (linear_recurrence_eq_lem_500.symm.trans (map_zero _).symm)
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp u h_step_hyp_39186).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w => (Ψ (f w)).1) (wittSubspaceDef_592.and (h_step_hyp_36856.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, e⟩ p0
  refine ⟨_, ⟨_, abelianHeightsDef_260, rfl⟩, ?_⟩
  have k := lo p1 complexAnalyticDef_38
  have z := h₁ _ ⟨_, abelianHeightsDef_260, rfl⟩
  generalize Ψ (f w) = p' at k e z
  have linear_recurrence_eq_lem_486 : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, linear_recurrence_eq_lem_486] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem mvpoly_poly_ne_zero_lem_254 (o : IsOpen U) (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ f U)
    (core_arithmetic_eq_lem_19028 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u)) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ f '' U, eval z P = 0) {x : MvPolynomial ι ℂ} (x₀ : x ∉ I)
    (hc : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {s : ℕ}
    (hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E)
    {y : Fin s → MvPolynomial ι ℂ} (hy : ConvexMeasureModNs2 I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ f '' U := by
  obtain ⟨d1, d2, ⟨g, d3⟩, core_arithmetic_le_lem_3474⟩ := hy
  have IsPolynomialRingsMemPred8 : ∀ z ∈ f '' U, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred, CoreArithmeticNs3668, CoreArithmeticNs1234⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separable_ne_zero_of_irred_lem_2 CoreArithmeticNs1878 IsValProdExistsPred
  obtain ⟨D₂, D2, card_iff_lem_18⟩ := core_arithmetic_le_lem_3474 x x₀
  choose D₃ G MatrixLinearNs238 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have CoreArithmeticNs646 : D ≠ 0 := hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => MatrixLinearNs238 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have h_step_hyp_42064 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => mvpoly_poly_analytic_eq_zero_lem (y j) z).prod (mvpoly_poly_analytic_eq_zero_lem g z)
  have matrixSumDef_10 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (mvpoly_poly_analytic_eq_zero_lem D _).comp analyticAt_fst
  have core_arithmetic_mem_of_det_lem : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (complex_analytic_eq_of_mvpoly_poly_lem_10 (G i) p).div (matrixSumDef_10 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (abs_ne_zero_of_mvpoly_poly_lem_4 CoreArithmeticNs1878 IsValProdExistsPred (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ f '' U} := by
    have matrix_linear_le_lem_368 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (core_arithmetic_mem_of_det_lem p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨isClosed_of_closure_subset ?_, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro ⟨p, p1, p2⟩ hp
      refine hc _ (matrix_linear_le_lem_368.closure_preimage_subset (f '' U) hp) fun e => ?_
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := CoreArithmeticNs1234 _ _ p2
      obtain rfl : Ψ z = p := Prod.ext matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
      exact (fac _ p1).2.1 (card_iff_lem_18 z matrix_linear_mem_lem_1776 (inv z matrix_linear_mem_lem_1776 p1 ▸ e))
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := CoreArithmeticNs1234 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    obtain ⟨u, hu, rfl⟩ : z ∈ f '' U := inv z matrix_linear_mem_lem_1776 p1 ▸ hp
    have := complex_analytic_eventually_of_finrank_diff_lem hs (o.mem_nhds hu) (matrix_linear_eq_lem_6810 u hu) (core_arithmetic_eq_lem_19028 u hu) (h_step_hyp_42064 _) (complex_analytic_eq_of_mvpoly_poly_lem_10 Q _) (by
      rw [deriv_eq_of_mvpoly_poly_lem_100]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (core_arithmetic_mem_of_det_lem _ p1).differentiableAt
      (fun z hz => CoreArithmeticNs3668 z (IsPolynomialRingsMemPred8 z hz)) (by
        filter_upwards [((matrixSumDef_10 D _).comp (h_step_hyp_42064 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (IsPolynomialRingsMemPred8 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hp p.2.2
    show Φ p.1 ∈ f '' U
    rwa [← matrix_linear_ne_zero_lem_38, inv z (IsPolynomialRingsMemPred8 z matrix_linear_mem_lem_1776) (matrix_linear_ne_zero_lem_38 ▸ p.2.1)]
  refine ⟨D, CoreArithmeticNs646, fun z hz e => ?_⟩
  have ne : ∃ z ∈ f '' U, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact CoreArithmeticNs646 (d1 D ((hI _).2 fun z hz => (polynomial_rings_eq_of_mvpoly_poly_lem_62 y z D).trans (c z hz)))
  obtain ⟨z₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, matrix_linear_ne_zero_lem_38, CoreArithmeticNs3668 z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776)⟩, by
    show Φ (Ψ z₀) ∈ f '' U
    rwa [inv z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, CoreArithmeticNs3668 z hz⟩

theorem complex_analytic_iff_of_mvpoly_poly_lem_6 (o : IsOpen U) (c : IsPreconnected U) (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ f U)
    (core_arithmetic_eq_lem_19028 : ∀ u ∈ U, Function.Injective (fderiv ℂ f u))
    (dim : ∀ y : Fin (Module.finrank ℂ E + 1) → ι, ∃ P, P ≠ 0 ∧ ∀ u ∈ U, eval (f u) (rename y P) = 0)
    {x : MvPolynomial ι ℂ} (x₀ : ∃ u ∈ U, eval (f u) x ≠ 0)
    (cl : ∀ z ∈ closure (f '' U), eval z x ≠ 0 → z ∈ f '' U) {v : ι → ℂ}
    (h : ∀ P, (∀ u ∈ U, eval (f u) P = 0) → eval v P = 0) : v ∈ closure (f '' U) := by
  classical
  obtain ⟨u₀, h_ne_zero_hyp_810, x₁⟩ := x₀
  obtain ⟨I, polynomial_rings_eq_lem_4420, hI⟩ := CoreArithmeticNs1462.MatrixLinearNs1492.mvpoly_poly_prime_eq_lem_4 o c ⟨u₀, h_ne_zero_hyp_810⟩ matrix_linear_eq_lem_6810
  have h_mem_hyp_1144 : ∀ P ∈ I, eval v P = 0 := fun P hP => h P ((hI P).1 hP)
  have IsPolynomialRingsMemPred8 : ∀ z ∈ closure (f '' U), ∀ P ∈ I, eval z P = 0 := fun z hz P hP =>
    closure_minimal (t := {z | eval z P = 0}) (Set.forall_mem_image.2 ((hI P).1 hP))
      (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hz
  obtain ⟨s, y, hy⟩ := mvpoly_poly_exists_lem_34 I
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E := by
    obtain ⟨s', y', -, a, b⟩ := CoreArithmeticNs1462.MatrixLinearNs1492.ideal_prime_lt_lem polynomial_rings_eq_lem_4420
    rw [Fintype.card_fin]
    refine le_trans (b := s') (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨Q, q₀, q⟩ := b fun j => y (Fin.castLE l j)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((hy.1 _ ?_).trans (map_zero _).symm))
      rwa [aeval_rename]
    · obtain ⟨Q, q₀, q⟩ := dim (y' ∘ Fin.castLE l)
      refine q₀ (rename_injective _ (Fin.castLE_injective l) ((a _ ?_).trans (map_zero _).symm))
      rw [rename_rename]
      exact (hI _).2 q
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := mvpoly_poly_ne_zero_lem_254 o matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_19028 (fun P => (hI P).trans (by simp))
    (fun e => x₁ ((hI x).1 e u₀ h_ne_zero_hyp_810)) cl hs hy
  clear c
  obtain ⟨h_eq_hyp_66, hη⟩ : ∃ h_eq_hyp_66, h_eq_hyp_66 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q CoreArithmeticNs1878 _ CoreArithmeticNs3668 CoreArithmeticNs1234 using hy.2.1
  have abelianHeightsDef_244 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (closure (f '' U) ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_eq_hyp_66 1}) := by
    choose C hC using fun i => norm_eq_zero_of_mvpoly_poly_lem_6 (CoreArithmeticNs1878 (X i)) h_eq_hyp_66
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      (isClosed_closure.inter (Metric.isClosed_closedBall.preimage abelianHeightsDef_244)) fun z hz i _ => ?_
    have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ closure (f '' U), (fun j => eval z (y j)) = h_eq_hyp_66 ∧ eval z g = eval v g := fun g => by
    obtain ⟨z, hz, e⟩ := (cp.image (abelianHeightsDef_244.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_eq_hyp_66, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have matrix_linear_le_lem_368 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_eq_hyp_66 :=
          ((complex_analytic_eq_of_mvpoly_poly_lem_10 (Q g) (h_eq_hyp_66, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((complex_analytic_frequently_of_mvpoly_poly_lem CoreArithmeticNs646 h_eq_hyp_66).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_eq_hyp_66, η ∈ Metric.ball h_eq_hyp_66 (min ε 1) from Metric.ball_mem_nhds h_eq_hyp_66 δ0) (matrix_linear_le_lem_368.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, CoreArithmeticNs3668 g v h_mem_hyp_1144, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ := norm_exists_of_poly_nat_deg_lem_2 ((CoreArithmeticNs1878 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (CoreArithmeticNs1878 g).natDegree_map])
        obtain ⟨z, matrix_linear_mem_lem_1776, rfl, rfl⟩ := CoreArithmeticNs1234 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨subset_closure (hD z matrix_linear_mem_lem_1776 a), (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_eq_hyp_66, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ closure (f '' U) | (fun j => eval z (y j)) = h_eq_hyp_66}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_eq_hyp_66)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((CoreArithmeticNs1878 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ closure (f '' U))
  choose i hi using ne
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩⟩)
    (by simp)] at matrix_linear_mem_lem_616
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) matrix_linear_mem_lem_616.symm

end CoreArithmeticNs1650.K.MatrixLinearNs718
