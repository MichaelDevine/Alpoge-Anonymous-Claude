import Proofs.PolynomialRings.KPolynomialRingsEqPart4
import Proofs.ComplexAnalytic.KClosedAbsExists
import Proofs.PolynomialRings.KPolyNatDeg
import Proofs.MatrixLinear.KMatrixLinearEqPart4

namespace CoreArithmeticNs1168.K

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem mvpoly_poly_ne_zero_lem_148 (h : Cone U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ IsClosedAbsExistsPred2 U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : ConvexMeasureModNs2 I y) : ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ IsClosedAbsExistsPred2 U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, core_arithmetic_le_lem_3474⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.absDef_314 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_62]
    exact hP u hu c
  have IsPolynomialRingsMemPred8 : ∀ z ∈ IsClosedAbsExistsPred2 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred, CoreArithmeticNs3668, CoreArithmeticNs1234⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separable_ne_zero_of_irred_lem_2 CoreArithmeticNs1878 IsValProdExistsPred
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_ne_zero_hyp_810)
  obtain ⟨D₂, D2, card_iff_lem_18⟩ := core_arithmetic_le_lem_3474 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_ne_zero_hyp_810, 1, (one_smul _ _).symm⟩)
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
      Φ p.1 ∈ IsClosedAbsExistsPred2 U f} := by
    have matrix_linear_le_lem_368 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (core_arithmetic_mem_of_det_lem p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(closed_eq_lem_16 h).preimage matrix_linear_le_lem_368, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := CoreArithmeticNs1234 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    obtain ⟨u, hu, c, rfl⟩ : z ∈ IsClosedAbsExistsPred2 U f := inv z matrix_linear_mem_lem_1776 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (card_iff_lem_18 _ matrix_linear_mem_lem_1776 (by simp))
    have := complex_analytic_prop_of_finrank_diff_lem h hs hu c0 (h_step_hyp_42064 _) (complex_analytic_eq_of_mvpoly_poly_lem_10 Q _) (by
      rw [deriv_eq_of_mvpoly_poly_lem_100]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (core_arithmetic_mem_of_det_lem _ p1).differentiableAt
      (fun z hz => CoreArithmeticNs3668 z (IsPolynomialRingsMemPred8 z hz)) (by
        filter_upwards [((matrixSumDef_10 D _).comp (h_step_hyp_42064 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (IsPolynomialRingsMemPred8 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hp p.2.2
    show Φ p.1 ∈ IsClosedAbsExistsPred2 U f
    rwa [← matrix_linear_ne_zero_lem_38, inv z (IsPolynomialRingsMemPred8 z matrix_linear_mem_lem_1776) (matrix_linear_ne_zero_lem_38 ▸ p.2.1)]
  refine ⟨D, CoreArithmeticNs646, fun z hz e => ?_⟩
  have ne : ∃ z ∈ IsClosedAbsExistsPred2 U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact CoreArithmeticNs646 (d1 D ((hI _).2 fun z hz => (polynomial_rings_eq_of_mvpoly_poly_lem_62 y z D).trans (c z hz)))
  obtain ⟨z₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, matrix_linear_ne_zero_lem_38, CoreArithmeticNs3668 z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776)⟩, by
    show Φ (Ψ z₀) ∈ IsClosedAbsExistsPred2 U f
    rwa [inv z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, CoreArithmeticNs3668 z hz⟩

open Filter Topology in
theorem Cone.complex_analytic_iff_of_mvpoly_poly_lem_6 (h : Cone U f) {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ IsClosedAbsExistsPred2 U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ IsClosedAbsExistsPred2 U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, complex_analytic_eq_zero_of_mvpoly_poly_lem_10 h⟩
  clear_value I
  have h_mem_hyp_1144 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have IsPolynomialRingsMemPred8 : ∀ z ∈ IsClosedAbsExistsPred2 U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := mvpoly_poly_exists_lem_34 I
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := mvpoly_poly_ne_zero_lem_148 h hI hU hy
  obtain ⟨h_eq_hyp_66, hη⟩ : ∃ h_eq_hyp_66, h_eq_hyp_66 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q CoreArithmeticNs1878 _ CoreArithmeticNs3668 CoreArithmeticNs1234 using hy.2.1
  have abelianHeightsDef_244 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (IsClosedAbsExistsPred2 U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_eq_hyp_66 1}) := by
    choose C hC using fun i => norm_eq_zero_of_mvpoly_poly_lem_6 (CoreArithmeticNs1878 (X i)) h_eq_hyp_66
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((closed_eq_lem_16 h).inter (Metric.isClosed_closedBall.preimage abelianHeightsDef_244)) fun z hz i _ => ?_
    have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ IsClosedAbsExistsPred2 U f, (fun j => eval z (y j)) = h_eq_hyp_66 ∧ eval z g = eval v g := fun g => by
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
        refine ⟨_, ⟨z, ⟨hD z matrix_linear_mem_lem_1776 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_eq_hyp_66, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ IsClosedAbsExistsPred2 U f | (fun j => eval z (y j)) = h_eq_hyp_66}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_eq_hyp_66)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((CoreArithmeticNs1878 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ IsClosedAbsExistsPred2 U f)
  choose i hi using ne
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩⟩)
    (by simp)] at matrix_linear_mem_lem_616
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) matrix_linear_mem_lem_616.symm

end CoreArithmeticNs1168.K
