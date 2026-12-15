import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.PolynomialRings.ILift

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Filter hiding curry
open Topology Polynomial Function
open MatrixLinearNs2372.MatrixLinearNs1428 (ComplexAnalyticNs60 zmodDef_250)
open MatrixLinearNs2372.ComplexAnalyticNs108.I (PolynomialRingsNs852 abs_sum_le_of_matrix_det_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90 MatrixLinearNs1134 CoreArithmeticOneNs complex_analytic_mem_lem_50 complex_analytic_eq_lem_334)
variable {g : CoreArithmeticNs1034} {μ d e E : Type} [Fintype μ] [Fintype d] [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 g d e)} {Q : ComplexAnalyticNs60 d e} {𝒞 : Set ((d → ℂ) × (e → ℂ))} {a : ℕ}

def SchemesCurvesNs922 (Ω : Set (complexAnalyticDef_90 g)) (x : complexAnalyticDef_90 g → E) (v₀ : complexAnalyticDef_90 g) : Prop := ∃ ψ : E → complexAnalyticDef_90 g, AnalyticAt ℂ ψ (x v₀) ∧
  (∀ᶠ v in 𝓝 v₀, ψ (x v) = v) ∧ ∀ᶠ y in 𝓝 (x v₀), (∃ v ∈ Ω, x v = y) → ψ y ∈ Ω ∧ x (ψ y) = y

theorem lift (matrix_deriv_coeff_eq_lem : ComplexAnalyticNs6.IsInjExistsPred34) (U : MatrixLinearNs1134 g μ) (hs : ComplexAnalyticNs6.CoreArithmeticNs82 U) {v₀} (h : v₀ ∈ U.Ω) : SchemesCurvesNs922 U.Ω U.x v₀ := by
  let Q : ComplexAnalyticNs60 μ (μ ⊕ Empty) := ⟨fun j => X - C (j.elim MvPolynomial.X Empty.elim), 1, one_ne_zero,
    fun j => by rw [leadingCoeff_X_sub_C], fun j => ⟨0, 1, by simp⟩⟩
  have hQ : ∀ v ∈ U.Ω, CoreArithmeticOneNs U Q (U.x v) (v, Empty.elim) := fun v core_arithmetic_eq_lem_15176 =>
    ⟨by simp [Q], core_arithmetic_eq_lem_15176, by rintro (j | ⟨⟨⟩⟩); simp [zmodDef_250, Q]⟩
  obtain ⟨σ, s1, -, s2⟩ := matrix_deriv_coeff_eq_lem g μ μ Empty U Q _ _ (hQ v₀ h)
  have k : ∀ᶠ v in 𝓝 v₀, (σ (U.x v)).1 = v := by
    filter_upwards [((U.matrix_linear_eq_lem_6810 v₀ h).continuousAt.prodMk (continuousAt_id.prodMk
      continuousAt_const)).eventually s2, U.isOpen.mem_nhds h] with v h1 h2
    exact (congrArg Prod.fst (h1 (hQ v h2))).symm
  refine ⟨fun y => (σ y).1, analyticAt_fst.comp s1, k, ?_⟩
  obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ := U.proper _ (isCompact_closedBall (U.x v₀) 1)
  have := K2.eventually_forall_of_forall_eventually (x₀ := U.x v₀)
    (P := fun y v => U.x v = y → (σ y).1 ∈ U.Ω ∧ U.x (σ y).1 = y) fun v core_arithmetic_eq_lem_15176 => by
      by_cases h0 : U.x v = U.x v₀
      · obtain ⟨γ, hγ, rfl⟩ := hs v (K1 core_arithmetic_eq_lem_15176) v₀ h h0
        filter_upwards [continuousAt_snd.eventually ((((complex_analytic_mem_lem_50 g v).2 γ (U.schemes_curves_eq_lem_3268 γ hγ v
          (K1 core_arithmetic_eq_lem_15176))).1.continuousAt.eventually k).and (U.isOpen.mem_nhds (K1 core_arithmetic_eq_lem_15176)))] with z hz e
        obtain ⟨a, b⟩ := U.schemes_curves_eq_lem_248 γ hγ _ hz.2
        rw [← e, ← b, hz.1]
        exact ⟨a, rfl⟩
      · exact ((((U.matrix_linear_eq_lem_6810 v (K1 core_arithmetic_eq_lem_15176)).continuousAt.comp_of_eq (continuousAt_snd (p := (U.x v₀, v)))
          rfl).ne_iff_eventually_ne continuousAt_fst).1 h0).mono fun z h1 h2 => (h1 h2).elim
  filter_upwards [Metric.closedBall_mem_nhds _ one_pos, this] with y core_arithmetic_le_lem_1694 y2
  rintro ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  obtain ⟨γ, hγ, h⟩ := PolynomialRingsNs1298 v core_arithmetic_eq_lem_15176 core_arithmetic_le_lem_1694
  exact y2 _ h (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).2

theorem SchemesCurvesNs32 (b : PolynomialRingsNs852 Q 𝒞) (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) {Ω : Set (complexAnalyticDef_90 g)} {x : complexAnalyticDef_90 g → E} (deriv_norm_integral_le_lem_2 : Ω ⊆ g.X)
    (st : ∀ γ, ∀ v ∈ Ω, complexAnalyticDef_36 γ v ∈ Ω ∧ x (complexAnalyticDef_36 γ v) = x v) (hs : ∀ v ∈ Ω, ∀ v' ∈ Ω, x v = x v' → ∃ γ, v' = complexAnalyticDef_36 γ v)
    (mvpoly_poly_le_of_submodule_lem : ∀ v ∈ Ω, SchemesCurvesNs922 Ω x v) (hh : Q.h = h ^ (a + 1)) (xs : (e → ℂ) → E)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → AnalyticAt ℂ xs p.2 ∧ ∃ v ∈ Ω, x v = xs p.2) :
    AnalyticMvpolyPolyStruct h {p : WittSubspaceNs134 g d e | MvPolynomial.eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ Ω ∧ x p.2.1 = xs p.2.2} ⊤ := by
  have h1 : ∀ {w}, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  refine ⟨fun h0 => Q.ne (by simp [hh, h0]), fun p hp => ⟨hp.1, fun γ _ => deriv_norm_integral_le_lem_2 hp.2.2.1⟩,
    fun γ _ p hp => ⟨hp.1, hp.2.1, (st γ _ hp.2.2.1).imp_right (·.trans hp.2.2.2)⟩,
    fun w₀ h0 => ?_, fun p hp => ?_⟩
  · obtain ⟨F, -, hF⟩ := abs_sum_le_of_matrix_det_lem Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        MvPolynomial.eval w h ≠ 0 ∧ (w, (σ w).2) ∈ 𝒞 ∧ (σ w).1 ∈ Ω ∧ x (σ w).1 = xs (σ w).2) ∧
        ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := b.artin_galois_eq_lem_34 c0 hs (h1 h0)
      obtain ⟨x1, v, core_arithmetic_eq_lem_15176, core_arithmetic_le_lem_5742⟩ := hx _ hs h0
      obtain ⟨ψ, p1, -, p2⟩ := mvpoly_poly_le_of_submodule_lem v core_arithmetic_eq_lem_15176
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      rw [core_arithmetic_le_lem_5742] at p1 p2
      refine ⟨fun w => (ψ (xs (y w)), y w), ?_, y2⟩
      filter_upwards [((p1.comp_of_eq (x1.comp_of_eq core_arithmetic_le_lem_1694 rfl) rfl).prod core_arithmetic_le_lem_1694).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, h_val_hyp_172,
        (x1.comp_of_eq core_arithmetic_le_lem_1694 rfl).continuousAt.eventually p2] with w a1 a2 a3 polynomial_rings_le_lem_1128
      exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128 (hx _ a3 a2).2⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.IsMvpolyPolyCardExistsPred10 w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    obtain ⟨-, -, -, polynomial_rings_exists_lem_148, a7⟩ := a1 s polynomial_rings_le_lem_1128
    obtain ⟨γ, e⟩ := hs _ polynomial_rings_exists_lem_148 _ hp.2.2.1 (by rw [a7, hp.2.2.2, polynomial_rings_le_lem_1056])
    exact ⟨γ, trivial, _, ⟨s, polynomial_rings_le_lem_1128, rfl⟩, Prod.ext e polynomial_rings_le_lem_1056⟩
  · obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := b.inj c0 (p.1, p.2.2) (h1 hp.1)
    obtain ⟨ψ, -, p1, -⟩ := mvpoly_poly_le_of_submodule_lem _ hp.2.2.1
    refine ⟨_, (((by fun_prop : Continuous fun q : WittSubspaceNs134 g d e => (q.1, q.2.2)).tendsto p).eventually abelianHeightsDef_260).and
      (((by fun_prop : Continuous fun q : WittSubspaceNs134 g d e => q.2.1).tendsto p).eventually p1),
      fun q hq q' hq' e => ?_⟩
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (complexAnalyticDef_38 ⟨hq.2.1, hq.1.2.1⟩ ⟨hq'.2.1, hq'.1.2.1⟩ e)).2
    exact Prod.ext e (Prod.ext (by rw [← hq.2.2, hq.1.2.2.2, this, ← hq'.1.2.2.2, hq'.2.2]) this)

theorem coreArithmeticDef_8 (c2 : ComplexAnalyticNs6.MatrixStruct112) {Γ} (c : AnalyticMvpolyPolyStruct h S Γ) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ, AnalyticMvpolyPolyStruct h (connectedComponentIn S p) Γ₁ ∧ ∀ γ ∈ Γ,
      ∀ q ∈ connectedComponentIn S p, (q.1, IsAbsEqPred26 γ q.2) ∈ connectedComponentIn S p → γ ∈ Γ₁ := by
  have sub := connectedComponentIn_subset S p
  have p0 := mem_connectedComponentIn hp
  have j := fun γ hγ q hq => (complex_analytic_mem_lem_50 g _).2 γ ((c.mem q (sub hq)).2 γ hγ)
  have key : ∀ γ ∈ Γ, ∀ q ∈ connectedComponentIn S p, (q.1, IsAbsEqPred26 γ q.2) ∈ connectedComponentIn S p →
      ∀ r ∈ connectedComponentIn S p, (r.1, IsAbsEqPred26 γ r.2) ∈ connectedComponentIn S p :=
    fun γ hγ q hq h r hr => (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image
      (fun r : WittSubspaceNs134 g d e => (r.1, IsAbsEqPred26 γ r.2)) fun r hr => (continuousAt_fst.prodMk
        (((j γ hγ r hr).1.continuousAt.comp_of_eq continuousAt_snd.fst rfl).prodMk
          continuousAt_snd.snd)).continuousWithinAt).subset_connectedComponentIn ⟨q, hq, rfl⟩
      (Set.forall_mem_image.2 fun r hr => c.schemes_curves_eq_lem_248 γ hγ r (sub hr)) ⟨r, hr, rfl⟩)
  obtain ⟨Γ₀, h0, c0⟩ := c2 g d e h S Γ c p hp
  refine ⟨
    { carrier := {γ ∈ Γ | (p.1, IsAbsEqPred26 γ p.2) ∈ connectedComponentIn S p}
      one_mem' := ⟨Γ.one_mem, by rw [IsAbsEqPred26, (complex_analytic_mem_lem_50 g _).1]; exact p0⟩
      mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
        rw [IsAbsEqPred26, ((j b hb.1 p p0).2.2.2 a).2]; exact key a ha.1 p p0 ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, key _ (Γ.inv_mem ha.1) _ ha.2 (by
        simp only [IsAbsEqPred26]
        rw [← ((j a ha.1 p p0).2.2.2 a⁻¹).2, inv_mul_cancel, (complex_analytic_mem_lem_50 g _).1]
        exact p0) p p0⟩ }, fun γ h => h.1, ⟨c.ne, fun q hq => ⟨(c0.mem q hq).1, fun γ hγ =>
      (c.mem q (sub hq)).2 γ hγ.1⟩, fun γ hγ => key γ hγ.1 p p0 hγ.2, fun w hw => ?_, c0.inj⟩,
    fun γ hγ q hq h => ⟨hγ, key γ hγ q hq h p p0⟩⟩
  obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := c0.loc w hw
  exact ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun q hq h => (polynomial_rings_eq_lem_3516 q hq h).imp fun γ h => ⟨⟨h0 h.1, c0.schemes_curves_eq_lem_248 γ h.1 p p0⟩, h.2⟩⟩

theorem linear_recurrence_eq_lem_954 {v : complexAnalyticDef_90 g} (h : v ∈ g.X) (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_36 γ v = complexAnalyticDef_36 (γ * δ⁻¹) (complexAnalyticDef_36 δ v) := by
  rw [← (((complex_analytic_mem_lem_50 g v).2 δ h).2.2.2 _).2, inv_mul_cancel_right]

variable {H : Type} [Group H] [Fintype H]
theorem polynomial_rings_eq_lem_3674 (φ : IsMultiplicativeSpectrumPoint g →* H) (c : AnalyticMvpolyPolyStruct h S ⊤) : AnalyticMvpolyPolyStruct h S φ.ker := by
  refine ⟨c.ne, fun p a => ⟨(c.mem p a).1, fun γ _ => (c.mem p a).2 γ trivial⟩, fun γ _ => c.schemes_curves_eq_lem_248 γ trivial,
    fun w a => ?_, c.inj⟩
  obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := c.loc w a
  refine ⟨r, hr, _, Set.finite_univ.image2 (fun k σ w => IsAbsEqPred26 (invFun φ k) (σ w)) mvpoly_poly_eq_lem_1986, ?_, fun p a k => ?_⟩
  · rintro _ ⟨k, -, σ, s, rfl⟩
    exact ⟨fun w l => (((complex_analytic_mem_lem_50 g _).2 _ ((c.mem _ ((polynomial_rings_eq_lem_4406 σ s).2 w l)).2 _ trivial)).1.comp_of_eq (analyticAt_fst.comp
      ((polynomial_rings_eq_lem_4406 σ s).1 w l)) rfl).prod (analyticAt_snd.comp ((polynomial_rings_eq_lem_4406 σ s).1 w l)), fun w l => c.schemes_curves_eq_lem_248 _ trivial _ ((polynomial_rings_eq_lem_4406 σ s).2 w l)⟩
  obtain ⟨γ, -, σ, s, e⟩ := polynomial_rings_eq_lem_3516 p a k
  exact ⟨γ * (invFun φ (φ γ))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, invFun_eq (f := φ) ⟨γ, rfl⟩, mul_inv_cancel], _,
    ⟨φ γ, trivial, σ, s, rfl⟩, e.trans (Prod.ext (linear_recurrence_eq_lem_954 ((c.mem _ ((polynomial_rings_eq_lem_4406 σ s).2 _ k)).2 1 trivial) _ _) rfl)⟩

theorem comp (c2 : ComplexAnalyticNs6.MatrixStruct112) (φ : IsMultiplicativeSpectrumPoint g →* H) (c : AnalyticMvpolyPolyStruct h S ⊤) (hs : ∀ w s v v', (w, v, s) ∈ S → (w, v', s) ∈ S → ∃ γ, v' = complexAnalyticDef_36 γ v)
    {Y : ℕ} (f : ∀ w, ∃ F : Finset (e → ℂ), F.card ≤ Y ∧ ∀ q, (w, q) ∈ S → q.2 ∈ F) {p} (hp : p ∈ S) :
    ∃ Γ ≤ φ.ker, AnalyticMvpolyPolyStruct h (connectedComponentIn S p) Γ ∧ IsCardExistsPred20 (Y * Fintype.card H : ℕ) (connectedComponentIn S p) Γ := by
  classical
  obtain ⟨Γ, g1, g2, coreArithmeticDef_2204⟩ := coreArithmeticDef_8 c2 (polynomial_rings_eq_lem_3674 φ c) hp
  refine ⟨Γ, g1, g2, fun w => ?_⟩
  have sub := connectedComponentIn_subset S p
  generalize connectedComponentIn S p = 𝒟 at sub coreArithmeticDef_2204
  obtain ⟨F, f1, f2⟩ := f w
  have tensor_liouville_eq_lem := fun (q : TensorLiouvilleUltraNs g e) (a : (w, q) ∈ 𝒟) => Classical.epsilon_spec (p := fun v => (w, v, q.2) ∈ S) ⟨q.1, sub a⟩
  choose! γ e using fun q a => hs w _ _ _ (tensor_liouville_eq_lem q a) (sub a)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun q => (q.2, φ (γ q))) {q | (w, q) ∈ 𝒟}
    ((F ×ˢ Finset.univ).filter (· ∈ _ '' _)) fun _ a => (Finset.mem_filter.1 a).2
  refine ⟨u, Nat.cast_le.2 ((Finset.card_image_of_injOn core_arithmetic_eq_lem_20322).ge.trans (wittMvpolyPolyDef_84 ▸ (Finset.card_filter_le _ _).trans
    ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ f1)))), u1, fun q a => ?_⟩
  obtain ⟨⟨v, s⟩, b, k⟩ := Finset.mem_image.1 (wittMvpolyPolyDef_84.ge (Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨f2 q (sub a), Finset.mem_univ _⟩, q, a, rfl⟩))
  obtain rfl : s = q.2 := congrArg Prod.fst k
  have : (v, q.2) = IsAbsEqPred26 (γ (v, q.2) * (γ q)⁻¹) q := Prod.ext ((e _ (u1 b)).trans ((linear_recurrence_eq_lem_954 ((c.mem _ (tensor_liouville_eq_lem q a)).2 1 trivial)
    _ _).trans (congrArg _ (e q a).symm))) rfl
  exact ⟨_, coreArithmeticDef_2204 _ (by rw [MonoidHom.mem_ker, map_mul, map_inv, (Prod.mk.inj k).2, mul_inv_cancel]) _ a (this ▸ u1 b), this ▸ b⟩

theorem polynomial_rings_eq_lem_2964 {κ : Type} [Fintype κ] (j : Bool) (v : Bool × κ → ℂ) : AnalyticAt ℂ (curry · j) v :=
  analyticAt_pi_iff.2 fun k => analyticAt_pi_iff.1 analyticAt_id (j, k)
abbrev cont_measurable_norm_eq_lem (g : CoreArithmeticNs1034) : CoreArithmeticNs1034 where
  κ := Bool × g.κ
  n := Unit
  Γ := Bool → g.Γ
  X := {v | ∀ j, curry v j ∈ g.X}
  a γ v p := g.a (γ p.1) (curry v p.1) p.2
  ρ := 1
  MatrixLinearNs1262 := 1
  WittSubspaceNs282 := 1
  E := 1
  op := isOpen_iff_mem_nhds.2 fun v h => eventually_all.2 fun j => (polynomial_rings_eq_lem_2964 j v).continuousAt.eventually (g.op.mem_nhds (h j))
  law v h := ⟨funext fun p => congrFun (g.law _ (h p.1)).1 p.2, fun γ => ⟨fun j => ((g.law _ (h j)).2 (γ j)).1,
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (((g.law _ (h p.1)).2 (γ p.1)).2.1.comp_of_eq (polynomial_rings_eq_lem_2964 p.1 v) rfl) p.2,
    fun δ => funext fun p => congrFun (((g.law _ (h p.1)).2 (γ p.1)).2.2 (δ p.1)) p.2⟩⟩
  inv := ⟨mul_one _, mul_one _⟩
theorem polynomial_rings_eq_lem_1886 (γ : IsMultiplicativeSpectrumPoint (cont_measurable_norm_eq_lem g)) {v : complexAnalyticDef_90 (cont_measurable_norm_eq_lem g)} (h : v ∈ (cont_measurable_norm_eq_lem g).X) (j : Bool) :
    curry (complexAnalyticDef_36 γ v) j = complexAnalyticDef_36 (γ j) (curry v j) := by rw [complex_analytic_eq_lem_334 γ h, complex_analytic_eq_lem_334 _ (h j)]; rfl

theorem polynomial_rings_exists_of_mvpoly_poly_lem_28 (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) (matrix_deriv_coeff_eq_lem : ComplexAnalyticNs6.IsInjExistsPred34) (c2 : ComplexAnalyticNs6.MatrixStruct112) (b : PolynomialRingsNs852 Q 𝒞) (U : MatrixLinearNs1134 g μ) (t : U.Γ = ⊤) (hs : ComplexAnalyticNs6.CoreArithmeticNs82 U)
    (φ : IsMultiplicativeSpectrumPoint (cont_measurable_norm_eq_lem g) →* H) (hh : Q.h = h ^ (a + 1)) {Y : ℕ} (hY : ∀ k, (Q.P k).natDegree ≤ Y) (xs : (e → ℂ) → Bool → μ → ℂ)
    (hx : ∀ p ∈ 𝒞, MvPolynomial.eval p.1 h ≠ 0 → ∀ j, AnalyticAt ℂ (xs · j) p.2 ∧ ∃ v ∈ U.Ω, U.x v = xs p.2 j)
    {p : WittSubspaceNs134 (cont_measurable_norm_eq_lem g) d e} (p1 : MvPolynomial.eval p.1 h ≠ 0) (p2 : (p.1, p.2.2) ∈ 𝒞)
    (core_arithmetic_ne_zero_lem_70 : ∀ j, curry p.2.1 j ∈ U.Ω ∧ U.x (curry p.2.1 j) = xs p.2.2 j) : ∃ S, ∃ Γ ≤ φ.ker, p ∈ S ∧ AnalyticMvpolyPolyStruct h S Γ ∧ IsConnected S ∧
      IsCardExistsPred20 (Y ^ Fintype.card e * Fintype.card H : ℕ) S Γ ∧
      ∀ q ∈ S, (q.1, q.2.2) ∈ 𝒞 ∧ ∀ j, curry q.2.1 j ∈ U.Ω ∧ U.x (curry q.2.1 j) = xs q.2.2 j := by
  have deriv_norm_integral_le_lem_2 : {v | ∀ j, curry v j ∈ U.Ω} ⊆ (cont_measurable_norm_eq_lem g).X := fun v a j => U.schemes_curves_eq_lem_3268 1 (one_mem _) _ (a j)
  have sp : ∀ v ∈ {v | ∀ j, curry v j ∈ U.Ω}, ∀ v' ∈ {v | ∀ j, curry v j ∈ U.Ω}, (fun j => U.x (curry v j)) =
      (fun j => U.x (curry v' j)) → ∃ γ : IsMultiplicativeSpectrumPoint (cont_measurable_norm_eq_lem g), v' = complexAnalyticDef_36 γ v := fun v a v' a' e => by
    choose γ _ k using fun j => hs _ (a j) _ (a' j) (congrFun e j)
    exact ⟨γ, funext fun p => congrFun ((k p.1).trans (polynomial_rings_eq_lem_1886 γ (deriv_norm_integral_le_lem_2 a) p.1).symm) p.2⟩
  have c := SchemesCurvesNs32 b c0 (x := fun v j => U.x (curry v j)) deriv_norm_integral_le_lem_2 (fun γ v a =>
    have k := fun j => polynomial_rings_eq_lem_1886 γ (deriv_norm_integral_le_lem_2 a) j ▸ U.schemes_curves_eq_lem_248 (γ j) (t.ge trivial) _ (a j)
    ⟨fun j => (k j).1, funext fun j => (k j).2⟩) sp (fun v a => by
      choose ψ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using fun j => lift matrix_deriv_coeff_eq_lem U hs (a j)
      exact ⟨fun y p => ψ p.1 (y p.1) p.2, analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 ((linear_recurrence_eq_lem_486 p.1).comp_of_eq
        (f := fun y : Bool → μ → ℂ => y p.1) (x := fun j => U.x (curry v j)) (analyticAt_pi_iff.1 analyticAt_id p.1) rfl) p.2, (eventually_all.2 fun j => (polynomial_rings_eq_lem_2964 j v).continuousAt.eventually
          (linear_recurrence_eq_lem_500 j)).mono fun _ k => funext fun p => congrFun (k p.1) p.2, (eventually_all.2 fun j =>
            ((continuous_apply j).tendsto fun j => U.x (curry v j)).eventually (linear_recurrence_eq_lem_320 j)).mono fun _ k ⟨_, l, e⟩ =>
              ⟨fun j => (k j ⟨_, l j, congrFun e j⟩).1, funext fun j => (k j ⟨_, l j, congrFun e j⟩).2⟩⟩) hh xs fun p a l => by
    choose k v v1 v2 using hx p a l
    exact ⟨analyticAt_pi_iff.2 k, uncurry v, v1, funext v2⟩
  have p0 := And.intro p1 (And.intro p2 (And.intro (fun j => (core_arithmetic_ne_zero_lem_70 j).1) (funext fun j => (core_arithmetic_ne_zero_lem_70 j).2)))
  obtain ⟨Γ, g1, g2, coreArithmeticDef_2204⟩ := comp c2 φ c (fun w s v v' k k' => sp v k.2.2.1 v' k'.2.2.1 (k.2.2.2.trans k'.2.2.2.symm))
    (fun w => (abs_sum_le_of_matrix_det_lem Q hY w).imp fun F => And.imp_right fun k q l => k (by rw [hh, map_pow]; exact pow_ne_zero _ l.1) _
      (b.root _ l.2.1)) p0
  exact ⟨_, Γ, g1, mem_connectedComponentIn p0, g2, isConnected_connectedComponentIn_iff.2 p0, coreArithmeticDef_2204, fun q k =>
    let ⟨_, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := connectedComponentIn_subset _ _ k; ⟨linear_recurrence_eq_lem_486, fun j => ⟨linear_recurrence_eq_lem_500 j, congrFun linear_recurrence_eq_lem_320 j⟩⟩⟩

end PureShimura.H.E
