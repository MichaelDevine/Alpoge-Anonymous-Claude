import Proofs.PolynomialRings.SchemesCurvesNs14PolyNatDeg
import Proofs.PolynomialRings.SchemesCurvesNs14PolynomialRingsStruct184
import Proofs.ArtinGalois.PolynomialRingsNs24JacobianArtinGalois994

namespace ExplicitBounds.SchemesCurvesNs14

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {f : E → ι → ℂ}

open Filter Topology in
theorem mvpoly_poly_ne_zero_lem_180 (h : SchemesCurvesNs274 U f) {I : Ideal (MvPolynomial ι ℂ)}
    (hI : ∀ P, P ∈ I ↔ ∀ z ∈ IsClosedAbsExistsPred U f, eval z P = 0) (hU : U.Nonempty) {s : ℕ}
    {y : Fin s → MvPolynomial ι ℂ} (hy : IsMvpolyPolyPropPred10 I y) :
      ∃ D : MvPolynomial (Fin s) ℂ, D ≠ 0 ∧
      ∀ z, (∀ P ∈ I, eval z P = 0) → eval (fun j => eval z (y j)) D ≠ 0 → z ∈ IsClosedAbsExistsPred U f := by
  obtain ⟨d1, d2, ⟨g, d3⟩, core_arithmetic_le_lem_3474⟩ := hy
  have hs : Fintype.card (Fin s) ≤ Module.finrank ℂ E + 1 := by
    by_contra c
    obtain ⟨P, P0, hP⟩ := h.mvpoly_poly_sum_exists_lem_16 (not_le.1 c) y
    refine P0 (d1 P ((hI _).2 ?_))
    rintro _ ⟨u, hu, c, rfl⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1342]
    exact hP u hu c
  have IsPolynomialRingsMemPred8 : ∀ z ∈ IsClosedAbsExistsPred U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨Q, CoreArithmeticNs1878, IsValProdExistsPred, CoreArithmeticNs3668, CoreArithmeticNs1234⟩ := d2 g
  obtain ⟨D₁, D1, sp⟩ := separable_ne_zero_of_irred_lem CoreArithmeticNs1878 IsValProdExistsPred
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := hU
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (h.ne u₀ h_ne_zero_hyp_810)
  obtain ⟨D₂, D2, card_iff_lem_18⟩ := core_arithmetic_le_lem_3474 (X i₀) fun c =>
    hi₀ (by simpa using (hI _).1 c _ ⟨u₀, h_ne_zero_hyp_810, 1, (one_smul _ _).symm⟩)
  choose D₃ G MatrixLinearNs238 hG using fun i => d3 (X i)
  obtain ⟨D, hD⟩ : ∃ D, D = D₁ * D₂ * ∏ i, D₃ i := ⟨_, rfl⟩
  have CoreArithmeticNs646 : D ≠ 0 :=
    hD ▸ mul_ne_zero (mul_ne_zero D1 D2) (Finset.prod_ne_zero_iff.2 fun i _ => MatrixLinearNs238 i)
  have fac : ∀ η, eval η D ≠ 0 → eval η D₁ ≠ 0 ∧ eval η D₂ ≠ 0 ∧ ∀ i, eval η (D₃ i) ≠ 0 :=
    fun η e => by
      rw [hD, map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at e
      exact ⟨e.1.1, e.1.2, fun i => e.2 i (Finset.mem_univ i)⟩
  let Ψ : (ι → ℂ) → (Fin s → ℂ) × ℂ := fun z => (fun j => eval z (y j), eval z g)
  let Φ : (Fin s → ℂ) × ℂ → ι → ℂ := fun p i => (G i).eval₂ (eval p.1) p.2 / eval p.1 (D₃ i)
  have h_step_hyp_42064 : ∀ z, AnalyticAt ℂ Ψ z := fun z =>
    (analyticAt_pi_iff.2 fun j => schemes_curves_eq_of_mvpoly_poly_lem_92 (y j) z).prod
      (schemes_curves_eq_of_mvpoly_poly_lem_92 g z)
  have matrixSumDef_10 : ∀ (D : MvPolynomial (Fin s) ℂ) (p : (Fin s → ℂ) × ℂ),
    AnalyticAt ℂ (fun p : (Fin s → ℂ) × ℂ => eval p.1 D) p := fun D p =>
      (schemes_curves_eq_of_mvpoly_poly_lem_92 D _).comp analyticAt_fst
  have core_arithmetic_mem_of_det_lem : ∀ p, eval p.1 D ≠ 0 → AnalyticAt ℂ Φ p := fun p e =>
    analyticAt_pi_iff.2 fun i => (schemes_curves_eq_of_mvpoly_poly_lem_50 (G i) p).div (matrixSumDef_10 _ p) ((fac _ e).2.2 i)
  have inv : ∀ z, (∀ P ∈ I, eval z P = 0) → eval (Ψ z).1 D ≠ 0 → Φ (Ψ z) = z := fun z hz e =>
    _root_.funext fun i => by
      have := hG i z hz
      rw [eval_X] at this
      exact (div_eq_iff ((fac _ e).2.2 i)).2 (this.symm.trans (mul_comm _ _))
  have pc := isPreconnected_iff_preconnectedSpace.1
    (abs_ne_zero_of_mvpoly_poly_lem_20 CoreArithmeticNs1878 IsValProdExistsPred (D := D) fun η e => sp _ (fac η e).1)
  have cl : IsClopen {p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧ Q.eval₂ (eval x.1) x.2 = 0} |
      Φ p.1 ∈ IsClosedAbsExistsPred U f} := by
    have matrix_linear_le_lem_368 : Continuous fun p : {x : (Fin s → ℂ) × ℂ | eval x.1 D ≠ 0 ∧
        Q.eval₂ (eval x.1) x.2 = 0} => Φ p.1 := continuous_iff_continuousAt.2 fun p =>
      (core_arithmetic_mem_of_det_lem p.1 p.2.1).continuousAt.comp continuousAt_subtype_val
    refine ⟨(closed_eq_lem_22 h).preimage matrix_linear_le_lem_368, isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨p, p1, p2⟩ hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := CoreArithmeticNs1234 _ _ p2
    obtain rfl : Ψ z = p := Prod.ext matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    obtain ⟨u, hu, c, rfl⟩ : z ∈ IsClosedAbsExistsPred U f := inv z matrix_linear_mem_lem_1776 p1 ▸ hp
    have c0 : c ≠ 0 := by
      rintro rfl
      exact (fac _ p1).2.1 (card_iff_lem_18 _ matrix_linear_mem_lem_1776 (by simp))
    have := schemes_curves_prop_of_finrank_diff_lem h hs hu c0 (h_step_hyp_42064 _) (schemes_curves_eq_of_mvpoly_poly_lem_50 Q _) (by
      rw [deriv_eq_of_mvpoly_poly_lem_146]
      exact (sp _ (fac _ p1).1).eval₂_derivative_ne_zero (RingHom.id ℂ)
        ((Polynomial.eval_map _ _).trans p2)) (core_arithmetic_mem_of_det_lem _ p1).differentiableAt
      (fun z hz => CoreArithmeticNs3668 z (IsPolynomialRingsMemPred8 z hz)) (by
        filter_upwards [((matrixSumDef_10 D _).comp (h_step_hyp_42064 _)).continuousAt.eventually_ne p1] with z a b
        exact inv z (IsPolynomialRingsMemPred8 z b) a)
    filter_upwards [continuousAt_subtype_val.eventually this] with p hp
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hp p.2.2
    show Φ p.1 ∈ IsClosedAbsExistsPred U f
    rwa [← matrix_linear_ne_zero_lem_38, inv z (IsPolynomialRingsMemPred8 z matrix_linear_mem_lem_1776) (matrix_linear_ne_zero_lem_38 ▸ p.2.1)]
  refine ⟨D, CoreArithmeticNs646, fun z hz e => ?_⟩
  have ne : ∃ z ∈ IsClosedAbsExistsPred U f, eval (Ψ z).1 D ≠ 0 := by
    by_contra c
    push Not at c
    exact CoreArithmeticNs646 (d1 D ((hI _).2 fun z hz => (polynomial_rings_eq_of_mvpoly_poly_lem_1342 y z D).trans (c z hz)))
  obtain ⟨z₀, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ne
  have := cl.eq_univ ⟨⟨Ψ z₀, matrix_linear_ne_zero_lem_38, CoreArithmeticNs3668 z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776)⟩, by
    show Φ (Ψ z₀) ∈ IsClosedAbsExistsPred U f
    rwa [inv z₀ (IsPolynomialRingsMemPred8 z₀ matrix_linear_mem_lem_1776) matrix_linear_ne_zero_lem_38]⟩
  exact inv z hz e ▸ Set.eq_univ_iff_forall.1 this ⟨Ψ z, e, CoreArithmeticNs3668 z hz⟩

open Filter Topology in
theorem SchemesCurvesNs274.complex_analytic_eq_of_mvpoly_poly_lem_58 (h : SchemesCurvesNs274 U f) {v : ι → ℂ} (h_ne_zero_hyp_954 : v ≠ 0)
    (h0 : ∀ P : MvPolynomial ι ℂ, (∀ u ∈ U, ∀ c : ℂ, eval (c • f u) P = 0) → eval v P = 0) :
    ∃ u ∈ U, ∃ c : ℂ, v = c • f u := by
  classical
  have hU : U.Nonempty := by
    by_contra c
    simpa using h0 1 fun u hu => absurd ⟨u, hu⟩ c
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ IsClosedAbsExistsPred U f, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ IsClosedAbsExistsPred U f, eval z P = 0 := fun _ => Iff.rfl
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by
    simpa using c _ ⟨_, hU.choose_spec, 1, rfl⟩, schemes_curves_eq_zero_of_mvpoly_poly_lem_12 h⟩
  clear_value I
  have h_mem_hyp_1144 : ∀ P ∈ I, eval v P = 0 := fun P hP =>
    h0 P fun u hu c => (hI P).1 hP _ ⟨u, hu, c, rfl⟩
  have IsPolynomialRingsMemPred8 : ∀ z ∈ IsClosedAbsExistsPred U f, ∀ P ∈ I, eval z P = 0 := fun z hz P hP => (hI P).1 hP z hz
  obtain ⟨s, y, hy⟩ := mvpoly_poly_exists_lem_172 I
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := mvpoly_poly_ne_zero_lem_180 h hI hU hy
  obtain ⟨h_eq_hyp_66, hη⟩ : ∃ h_eq_hyp_66, h_eq_hyp_66 = fun j => eval v (y j) := ⟨_, rfl⟩
  choose Q CoreArithmeticNs1878 _ CoreArithmeticNs3668 CoreArithmeticNs1234 using hy.2.1
  have abelianHeightsDef_244 : Continuous fun z : ι → ℂ => fun j => eval z (y j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have cp : IsCompact (IsClosedAbsExistsPred U f ∩ {z | (fun j => eval z (y j)) ∈ Metric.closedBall h_eq_hyp_66 1}) := by
    choose C hC using fun i => norm_eq_zero_of_mvpoly_poly_lem (CoreArithmeticNs1878 (X i)) h_eq_hyp_66
    refine (isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((closed_eq_lem_22 h).inter (Metric.isClosed_closedBall.preimage abelianHeightsDef_244)) fun z hz i _ => ?_
    have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
    rw [eval_X] at this
    exact mem_closedBall_zero_iff.2 (hC i _ hz.2 _ this)
  have lim : ∀ g, ∃ z ∈ IsClosedAbsExistsPred U f, (fun j => eval z (y j)) = h_eq_hyp_66 ∧ eval z g = eval v g :=
    fun g => by
    obtain ⟨z, hz, e⟩ :=
      (cp.image (abelianHeightsDef_244.prodMk (MvPolynomial.continuous_eval g))).isClosed.closure_subset
      (a := (h_eq_hyp_66, eval v g)) (Metric.mem_closure_iff.2 fun ε hε => by
        have δ0 : 0 < min ε 1 := lt_min hε one_pos
        have matrix_linear_le_lem_368 : ContinuousAt (fun η : Fin s → ℂ => ‖(Q g).eval₂ (eval η) (eval v g)‖) h_eq_hyp_66 :=
          ((schemes_curves_eq_of_mvpoly_poly_lem_50 (Q g) (h_eq_hyp_66, eval v g)).continuousAt.comp_of_eq
            (continuous_id.prodMk continuous_const).continuousAt rfl).norm
        obtain ⟨η, a, b, c⟩ := ((polynomial_rings_frequently_of_mvpoly_poly_lem_2 CoreArithmeticNs646 h_eq_hyp_66).and_eventually (Eventually.and
          (show ∀ᶠ η in 𝓝 h_eq_hyp_66, η ∈ Metric.ball h_eq_hyp_66 (min ε 1) from Metric.ball_mem_nhds h_eq_hyp_66 δ0)
            (matrix_linear_le_lem_368.eventually_lt_const (u := min ε 1 ^ (Q g).natDegree) (by
            beta_reduce
            rw [hη, CoreArithmeticNs3668 g v h_mem_hyp_1144, norm_zero]; positivity)))).exists
        obtain ⟨r, r1, r2⟩ :=
          norm_exists_of_poly_nat_deg_lem_4 ((CoreArithmeticNs1878 g).map (eval η)) (t := eval v g) δ0.le
          (by rwa [Polynomial.eval_map, (CoreArithmeticNs1878 g).natDegree_map])
        obtain ⟨z, matrix_linear_mem_lem_1776, rfl, rfl⟩ := CoreArithmeticNs1234 g η r ((Polynomial.eval_map _ _).symm.trans r1)
        refine ⟨_, ⟨z, ⟨hD z matrix_linear_mem_lem_1776 a, (Metric.mem_ball.1 b).le.trans (min_le_right _ _)⟩, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_comm h_eq_hyp_66, dist_eq_norm (eval v g)]
        exact (max_lt b r2).trans_le (min_le_left _ _))
    exact ⟨z, hz.1, Prod.ext_iff.1 e⟩
  have fin : {z ∈ IsClosedAbsExistsPred U f | (fun j => eval z (y j)) = h_eq_hyp_66}.Finite :=
    (Set.Finite.pi' fun i => (((Q (X i)).map (eval h_eq_hyp_66)).roots.toFinset).finite_toSet).subset
      fun z hz i => by
        have := CoreArithmeticNs3668 (X i) z (IsPolynomialRingsMemPred8 z hz.1)
        rw [eval_X, hz.2, ← Polynomial.eval_map] at this
        exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((CoreArithmeticNs1878 _).map _).ne_zero).2 this)
  by_contra c
  have ne : ∀ z : fin.toFinset, ∃ i, v i ≠ z.1 i := fun z => Function.ne_iff.1 fun e =>
    c (e ▸ (fin.mem_toFinset.1 z.2).1 : v ∈ IsClosedAbsExistsPred U f)
  choose i hi using ne
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := lim (∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))))
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨z, fin.mem_toFinset.2 ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩⟩)
    (by simp)] at matrix_linear_mem_lem_616
  exact Finset.prod_ne_zero_iff.2 (fun z _ => by simpa [sub_eq_zero] using hi z) matrix_linear_mem_lem_616.symm

end ExplicitBounds.SchemesCurvesNs14

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.SchemesCurvesNs14

open MvPolynomial

abbrev MvpolyPolyStruct266 : Type := integralClosure ℤ artinGaloisDef_782

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J : Type}
  [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {U : Set E} {f : ∀ j, E → ι j → ℂ}

theorem mvpoly_poly_eq_zero_lem_68 {A : Type} [Field A] {σ : Type} [Finite σ] {α : Type} (e : A →+* ℂ)
    (p : α → σ → ℂ) (W : Set α) : ∃ S : Finset (MvPolynomial σ A), ∀ x : σ → ℂ,
      (∀ m ∈ S, eval₂ e x m = 0) ↔
        ∀ m : MvPolynomial σ A, (∀ a ∈ W, eval₂ e (p a) m = 0) → eval₂ e x m = 0 := by
  let I : Ideal (MvPolynomial σ A) :=
    { carrier := {m | ∀ a ∈ W, eval₂ e (p a) m = 0}
      add_mem' := fun {a b} ha hb u hu => by rw [eval₂_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c m hm u hu => by rw [smul_eq_mul, eval₂_mul, hm u hu, mul_zero] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  refine ⟨S, fun x => ⟨fun h m hm => ?_, fun h m hm => h m ?_⟩⟩
  · have : I ≤ RingHom.ker (eval₂Hom e x) := by
      rw [← hS]
      exact Submodule.span_le.2 fun m hm => h m hm
    exact this hm
  · have : m ∈ I := hS ▸ Submodule.subset_span hm
    exact this

theorem complex_analytic_eq_of_mvpoly_poly_lem_56 {F Ω σ β : Type} [Field F] [Field Ω] [Algebra F Ω]
    (B : Module.Basis β F Ω)
    (m : MvPolynomial σ Ω) : ∃ g : β →₀ MvPolynomial σ F, ∀ x : σ → Ω,
      eval x m = g.sum fun b p => eval₂ (algebraMap F Ω) x p * B b := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨(B.repr a).mapRange (monomial d) (by simp), fun x => ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp), eval_monomial]
    conv_lhs => rw [← B.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [eval₂_monomial, Algebra.smul_def]
    ring
  | add p q hp hq =>
    obtain ⟨g, hg⟩ := hp
    obtain ⟨g', hg'⟩ := hq
    refine ⟨g + g', fun x => ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [eval₂_add, add_mul]), map_add, hg, hg']

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_4 {F Ω σ : Type} [Field F] [Field Ω] (e : F →+* Ω)
    (m : MvPolynomial σ Ω) :
    ∃ S : Finset (MvPolynomial σ F), (∀ x : σ → Ω, (∀ p ∈ S, eval₂ e x p = 0) → eval x m = 0) ∧
      ∀ w : σ → F, eval (fun i => e (w i)) m = 0 → ∀ p ∈ S, eval w p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace F Ω
  obtain ⟨g, hg⟩ := complex_analytic_eq_of_mvpoly_poly_lem_56 B m
  refine ⟨g.support.image g, fun x hx => ?_, fun w hw p hp => ?_⟩
  · rw [hg]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := hx _ (Finset.mem_image_of_mem g hb)
    exact mul_eq_zero_of_left this _
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
    refine linearIndependent_iff'.1 B.linearIndependent g.support (fun b => eval w (g b)) ?_ b hb
    rw [← hw, hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def]
    congr 1
    exact eval₂_comp e w (g b)

theorem mvpoly_poly_exists_lem_234 {σ : Type} (m : MvPolynomial σ artinGaloisDef_782) :
    ∃ (N : ℤ) (m' : MvPolynomial σ MvpolyPolyStruct266),
    N ≠ 0 ∧ map (algebraMap MvpolyPolyStruct266 artinGaloisDef_782) m' = C (N : artinGaloisDef_782) * m := by
  induction m using MvPolynomial.induction_on' with
  | monomial d a =>
    have ha : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ artinGaloisDef_782).2
        ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a)
    obtain ⟨N, hN, hi⟩ := ha.exists_integral_multiple
    refine ⟨N, monomial d ⟨N • a, hi⟩, hN, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    exact zsmul_eq_mul a N
  | add p q hp hq =>
    obtain ⟨N, m, hN, hm⟩ := hp
    obtain ⟨N', m', hN', hm'⟩ := hq
    refine ⟨N * N', C (N' : MvpolyPolyStruct266) * m + C (N : MvpolyPolyStruct266) * m', mul_ne_zero hN hN', ?_⟩
    simp only [map_add, map_mul, hm, hm', map_intCast, Int.cast_mul]
    ring

theorem analytic_eq_of_mvpoly_poly_lem_4 {σ : Type} {A : Type} [CommRing A] (e : A →+* ℂ) {g : σ → E → ℂ}
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) U) (m : MvPolynomial σ A) :
    AnalyticOnNhd ℂ (fun u => eval₂ e (fun i => g i u) m) U := by
  induction m using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hg i)

omit [∀ j, Fintype (ι j)] in
theorem prod_mem_lem_268 [DecidableEq J] (P : ∀ j, ι j → ℂ) (x : ∀ j, ι j) (j : J) (i : ι j) :
    ∏ k, P k (Function.update x j i k) = P j i * ∏ k ∈ Finset.univ.erase j, P k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [FiniteDimensional ℂ E] [Fintype J] in
theorem analytic_eq_lem {j : J} (h : AnalyticOnNhd ℂ (f j) U) (i : ι j) :
    AnalyticOnNhd ℂ (fun u => f j u i) U :=
  fun u hu => analyticAt_pi_iff.1 (h u hu) i

theorem prod_eq_lem_52 [DecidableEq J] (h : ComplexAnalyticNs106 U f) :
    SchemesCurvesNs274 U fun u (x : ∀ j, ι j) => ∏ j, f j u (x j) where
  isOpen := h.isOpen
  conn := h.conn
  matrix_linear_eq_lem_6810 := fun u hu => analyticAt_pi_iff.2 fun x =>
    Finset.analyticAt_fun_prod _ fun j _ => analytic_eq_lem (h.matrix_linear_eq_lem_6810 j) _ u hu
  ne := fun u hu h0 => by
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    exact Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
  matrix_linear_exists_lem_198 := by
    obtain ⟨K, hK, hU, hc⟩ := h.matrix_linear_exists_lem_198
    refine ⟨K, hK, hU, fun u hu => ?_⟩
    obtain ⟨k, hk, hc⟩ := hc u hu
    choose c hc using hc
    refine ⟨k, hk, ∏ j, c j, funext fun x => ?_⟩
    simp [hc, Finset.prod_mul_distrib]
  core_arithmetic_eq_lem_19028 := fun u hu t c hc => by
    refine h.core_arithmetic_eq_lem_19028 u hu t fun j => ?_
    choose x hx using fun j => Function.ne_iff.1 (h.ne u hu j)
    set g : E → ℂ := fun u => ∏ k ∈ Finset.univ.erase j, f k u (x k) with hg
    have hg0 : g u ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have hgd : DifferentiableAt ℂ g u :=
      (Finset.analyticAt_fun_prod _ fun k _ =>
        analytic_eq_lem (h.matrix_linear_eq_lem_6810 k) _ u hu).differentiableAt
    have hF : ∀ y : ∀ j, ι j, DifferentiableAt ℂ (fun u => ∏ j, f j u (y j)) u := fun y =>
      (Finset.analyticAt_fun_prod _ fun k _ =>
        analytic_eq_lem (h.matrix_linear_eq_lem_6810 k) _ u hu).differentiableAt
    have hf : ∀ i, DifferentiableAt ℂ (fun u => f j u i) u := fun i =>
      (analytic_eq_lem (h.matrix_linear_eq_lem_6810 j) i u hu).differentiableAt
    refine ⟨c - fderiv ℂ g u t / g u, funext fun i => ?_⟩
    have h1 := congrFun hc (Function.update x j i)
    rw [fderiv_pi hF] at h1
    simp only [ContinuousLinearMap.pi_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (fun u => ∏ k, f k u (Function.update x j i k)) = fun u => f j u i * g u :=
      funext fun u => prod_mem_lem_268 (fun k => f k u) x j i
    have h3 := prod_mem_lem_268 (fun k => f k u) x j i
    have h4 : fderiv ℂ (f j) u t i = fderiv ℂ (fun u => f j u i) u t := by
      have := fderiv_pi hf
      exact congrFun (congrArg (fun L : E →L[ℂ] ι j → ℂ => L t) this) i
    rw [h2, h3, fderiv_fun_mul (hf i) hgd] at h1
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    rw [h4, Pi.smul_apply, smul_eq_mul]
    change _ = c * (_ * g u) at h1
    field_simp
    linear_combination h1

theorem ComplexAnalyticNs106.MvpolyPolyMvpolyStruct20 (h : ComplexAnalyticNs106 U f) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ),
    ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs2236 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  classical
  obtain ⟨S, hS⟩ := mvpoly_poly_eq_zero_lem_68 (RingHom.id ℂ)
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  refine ⟨S, fun P hP => ⟨fun hM => ?_, ?_⟩⟩
  · choose x hx using fun j => Function.ne_iff.1 (hP j)
    have core_arithmetic_eq_lem_15176 : (fun y : ∀ j, ι j => ∏ j, P j (y j)) ≠ 0 := fun h0 =>
      Finset.prod_ne_zero_iff.2 (fun j _ => hx j) (congrFun h0 x)
    have key : ∀ (z : (Σ j, ι j) → ℂ) (Q : MvPolynomial (∀ j, ι j) ℂ),
        eval₂ (RingHom.id ℂ) z (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q) =
          eval (fun y => ∏ j, z ⟨j, y j⟩) Q := fun z Q => by
      have := eval₂Hom_bind₁ (RingHom.id ℂ) z (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q
      simp only [map_prod, eval₂Hom_X'] at this
      exact this
    obtain ⟨u, hu, c, hc⟩ := (prod_eq_lem_52 h).complex_analytic_eq_of_mvpoly_poly_lem_58 core_arithmetic_eq_lem_15176 fun Q hQ => by
      have := (hS _).1 (hM fun _ => 1) (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q)
        fun a ha => by
          rw [key, ← hQ a.1 ha (∏ j, a.2 j)]
          congr 2
          funext y
          simp [Finset.prod_mul_distrib]
      rw [key] at this
      simpa using this
    refine ⟨u, hu, fun j => ⟨c * (∏ k ∈ Finset.univ.erase j, f k u (x k)) /
      ∏ k ∈ Finset.univ.erase j, P k (x k), funext fun i => ?_⟩⟩
    have h0 : ∏ k ∈ Finset.univ.erase j, P k (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have h1 := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [prod_mem_lem_268 P, prod_mem_lem_268 fun k => f k u] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

theorem ComplexAnalyticNs106.complex_analytic_iff_of_mvpoly_poly_lem_2 {K : Type} [Fintype K] {κ : K → Type} [∀ k,
    Fintype (κ k)]
    {g : ∀ k, E → κ k → ℂ} (h : ComplexAnalyticNs106 U g) (matrix_linear_eq_lem_6810 : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0) (matrix_linear_exists_lem_198 : ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ u ∈ U, ∃ x ∈ C,
      (∀ j, ∃ c : ℂ, f j u = c • f j x) ∧ ∀ k, ∃ c : ℂ, g k u = c • g k x) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) ℂ), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs2236 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u) := by
  let _ : ∀ x : J ⊕ K, Fintype (Sum.elim ι κ x) := fun x =>
    Sum.rec (motive := fun x => Fintype (Sum.elim ι κ x)) (fun j => inferInstanceAs (Fintype (ι j)))
      (fun k => inferInstanceAs (Fintype (κ k))) x
  have H : ComplexAnalyticNs106 U (Sum.rec (motive := fun x => E → Sum.elim ι κ x → ℂ) f g) :=
    { isOpen := h.isOpen
      conn := h.conn
      matrix_linear_eq_lem_6810 := fun x => by
        cases x with
        | inl j => exact matrix_linear_eq_lem_6810 j
        | inr k => exact h.matrix_linear_eq_lem_6810 k
      ne := fun u hu x => by
        cases x with
        | inl j => exact ne u hu j
        | inr k => exact h.ne u hu k
      matrix_linear_exists_lem_198 := by
        obtain ⟨C, hC, hU, hc⟩ := matrix_linear_exists_lem_198
        refine ⟨C, hC, hU, fun u hu => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hc u hu
        refine ⟨y, hy, fun x => ?_⟩
        cases x with
        | inl j => exact h1 j
        | inr k => exact h2 k
      core_arithmetic_eq_lem_19028 := fun u hu t ht => h.core_arithmetic_eq_lem_19028 u hu t fun k => ht (.inr k) }
  obtain ⟨S, hS⟩ := H.MvpolyPolyMvpolyStruct20
  obtain ⟨S', hS'⟩ := PolynomialRingsNs2236.matrix_linear_iff_lem_506 S
  refine ⟨S', fun P hP => ?_⟩
  rw [hS' ℂ (RingHom.id ℂ) P]
  constructor
  · rintro ⟨Q, hQ, hM⟩
    obtain ⟨u, hu, hc⟩ := (hS _ fun x => by
      cases x with
      | inl j => exact hP j
      | inr k => exact hQ k).1 hM
    exact ⟨u, hu, fun j => hc (.inl j)⟩
  · rintro ⟨u, hu, hc⟩
    refine ⟨fun k => g k u, h.ne u hu, (hS _ fun x => ?_).2 ⟨u, hu, fun x => ?_⟩⟩
    · cases x with
      | inl j => exact hP j
      | inr k => exact h.ne u hu k
    · cases x with
      | inl j => exact hc j
      | inr k => exact ⟨1, (one_smul ℂ (g k u)).symm⟩

theorem PolynomialRingsNs2236.complex_analytic_prop_of_mvpoly_poly_lem_12 (matrix_linear_eq_lem_6810 : ∀ j,
    AnalyticOnNhd ℂ (f j) U) (ne : ∀ u ∈ U, ∀ j, f j u ≠ 0)
    {S : Finset (MvPolynomial (Σ j, ι j) ℂ)} (h : ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs2236 (RingHom.id ℂ) S P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ, P j = c • f j u))
    (e : artinGaloisDef_782 →+* ℂ) {T : Set E} (hT : T ⊆ U)
    (hd : ∀ g : E → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ T, g u = 0) → ∀ u ∈ U, g u = 0)
    (ha : ∀ u ∈ T, ∀ j, ∃ (c : ℂ) (w : ι j → artinGaloisDef_782), f j u = c • fun i => e (w i)) :
    ∃ S' : Finset (MvPolynomial (Σ j, ι j) MvpolyPolyStruct266), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (PolynomialRingsNs2236 (e.comp (algebraMap MvpolyPolyStruct266 artinGaloisDef_782)) S' P ↔ ∃ u ∈ U, ∀ j, ∃ c : ℂ,
        P j = c • f j u) := by
  classical
  obtain ⟨S₀, hS⟩ := mvpoly_poly_eq_zero_lem_68 e
    (fun (a : E × (J → ℂ)) (x : Σ j, ι j) => a.2 x.1 * f x.1 a.1 x.2) {a | a.1 ∈ U}
  choose N r hN hr using fun m : MvPolynomial (Σ j, ι j) artinGaloisDef_782 => mvpoly_poly_exists_lem_234 m
  have IsConvexMeasureExistsPred82 : ∀ P : ∀ j, ι j → ℂ, PolynomialRingsNs2236 (e.comp (algebraMap MvpolyPolyStruct266 artinGaloisDef_782))
    (S₀.image r) P ↔ PolynomialRingsNs2236 e S₀ P := by
    intro P
    refine forall_congr' fun c => ?_
    rw [Finset.forall_mem_image]
    refine forall₂_congr fun m _ => ?_
    rw [← eval₂_map, hr, eval₂_mul, eval₂_C, map_intCast]
    simp [hN m]
  refine ⟨S₀.image r, fun P hP => ?_⟩
  rw [IsConvexMeasureExistsPred82]
  constructor
  · intro hM
    refine (h P hP).1 fun c m hm => ?_
    obtain ⟨R, hR, hR'⟩ := complex_analytic_eq_zero_of_mvpoly_poly_lem_4 e m
    refine hR _ fun p hp => (hS _).1 (hM c) p fun a ha' => ?_
    refine hd _ (analytic_eq_of_mvpoly_poly_lem_4 e (g := fun (x : Σ j, ι j) u => a.2 x.1 * f x.1 u x.2)
      (fun x => analyticOnNhd_const.mul (analytic_eq_lem (matrix_linear_eq_lem_6810 x.1) x.2)) p) (fun u hu =>
        ?_) a.1 ha'
    choose b w hw using ha u hu
    have hb : ∀ j, b j ≠ 0 := fun j h0 => ne u (hT hu) j (by rw [hw, h0, zero_smul])
    have h1 : PolynomialRingsNs2236 (RingHom.id ℂ) S fun j => f j u :=
      (h _ (ne u (hT hu))).2 ⟨u, hT hu, fun j => ⟨1, (one_smul _ _).symm⟩⟩
    have h2 : PolynomialRingsNs2236 (RingHom.id artinGaloisDef_782) R w := fun d q hq => by
      refine hR' (fun x => d x.1 * w x.1 x.2) ?_ q hq
      have := h1 (fun j => e (d j) / b j) m hm
      rw [← this]
      change eval₂ (RingHom.id ℂ) _ m = _
      congr 1
      funext x
      have := hb x.1
      simp only [hw, Pi.smul_apply, smul_eq_mul, map_mul]
      field_simp
    have h3 := (PolynomialRingsNs2236.map e).2 h2 (fun j => a.2 j * b j) p hp
    simpa [hw, mul_assoc] using h3
  · rintro ⟨u, hu, hc⟩ c'
    choose c hc using hc
    refine (hS _).2 fun m hm => ?_
    have := hm (u, fun j => c' j * c j) hu
    simpa [hc, mul_assoc] using this

end ExplicitBounds.SchemesCurvesNs14

end
