import Proofs.ComplexAnalytic.MatrixLinearNs1428Lift
import Proofs.CombinatoricsGraph.PGeneric

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.P
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

theorem linear_recurrence_le_lem : IsComplexAnalyticEqPred90 := fun val_fld_4472 d _ h f h0 hf hg =>
  polynomial_rings_not_of_val_lem_2 h f (val_fld_4472 d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem complex_analytic_mem_lem_48 : IsComplexAnalyticEqPred12 := by
  intro complex_analytic_mem_lem_50 analytic_eq_lem_38 G d e _ _ h S Γ hS f hf coeff_ne_zero_of_val_lem
  have hI : I ∈ MatrixLinearNs4 := by simp [MatrixLinearNs4]
  have ho : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hS.loc (f I) (coeff_ne_zero_of_val_lem I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => analytic_eq_lem_38 G d e h S Γ hS f hf coeff_ne_zero_of_val_lem I hI _ ((polynomial_rings_eq_lem_4406 σ hσ).2 _ (mem_ball_self hr))
  choose! B WittSubspaceNs1172 SchemesCurvesNs650 CoreArithmeticNs626 using this
  refine ⟨B '' 𝓑, mvpoly_poly_eq_lem_1986.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨WittSubspaceNs1172 σ hσ, CoreArithmeticNs626 σ hσ⟩
  obtain ⟨β, c1, c2, matrix_linear_eq_lem_12938⟩ := analytic_eq_lem_38 G d e h S Γ hS f hf coeff_ne_zero_of_val_lem u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := polynomial_rings_eq_lem_3516 _ (matrix_linear_eq_lem_12938 I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun t => IsAbsEqPred26 γ (B σ t)) MatrixLinearNs4 := fun t ht =>
    (AnalyticAt.comp (g := complexAnalyticDef_36 γ) (f := fun t => (B σ t).1)
      ((complex_analytic_mem_lem_50 G _).2 γ ((hS.mem _ (CoreArithmeticNs626 σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (WittSubspaceNs1172 σ hσ t ht))).prod (analyticAt_snd.comp (WittSubspaceNs1172 σ hσ t ht))
  have e2 : β I = IsAbsEqPred26 γ (B σ I) := by rw [SchemesCurvesNs650 σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (matrix_linear_eq_lem_12938 I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, IsAbsEqPred26 γ (B σ t)) ∈ W :=
    ((hf I hI).prod (matrix_linear_eq_lem_6810 I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq matrix_linear_eq_lem_6810 (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨matrix_linear_eq_lem_12938 t a3, a1⟩ ⟨hS.schemes_curves_eq_lem_248 γ hγ _ (CoreArithmeticNs626 σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)}
  {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}

def val_prod_le_lem (S : Set (WittSubspaceNs134 G d e)) (F : WittSubspaceNs134 G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem analytic_mem_of_mvpoly_poly_lem_4 (hS : AnalyticMvpolyPolyStruct h S Γ) {F : WittSubspaceNs134 G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, IsAbsEqPred26 γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → TensorLiouvilleUltraNs G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, val_prod_le_lem S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := polynomial_rings_eq_lem_3516 _ hq hx
    have e2 : q = IsAbsEqPred26 γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((polynomial_rings_eq_lem_4406 σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (polynomial_rings_eq_lem_4406 σ hσ).2 x hx, rfl⟩

theorem complex_analytic_exists_lem_82 (fl : IsMvpolyPolyAnalyticExistsPred6) (hS : AnalyticMvpolyPolyStruct h S Γ) {F : WittSubspaceNs134 G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, IsAbsEqPred26 γ p.2) = F p) {a : ℂ → d → ℂ} (ha : ArtinGaloisNs2378 h a) :
    ∃ 𝓑 : Set (ℂ → WittSubspaceNs134 G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ val_prod_le_lem S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, mvpoly_poly_eq_lem_1986.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((polynomial_rings_eq_lem_4406 β hβ).1 u hu), (polynomial_rings_eq_lem_4406 β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := polynomial_rings_eq_lem_3516 u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((polynomial_rings_eq_lem_4406 β hβ).2 u hu)).symm⟩
end

theorem complex_analytic_eq_lem_740 : IsComplexAnalyticEqPred228 := by
  intro _ val_fld_4472 fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := mvpoly_poly_ne_zero_lem_112 h (val_prod_le_lem S F) (val_fld_4472 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := analytic_mem_of_mvpoly_poly_lem_4 hS hF hw
    refine ⟨r, hr, _, mvpoly_poly_eq_lem_1986.image _, ?_, polynomial_rings_eq_lem_3516⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((polynomial_rings_eq_lem_4406 σ hσ).2 x hx))
      (analyticAt_id.prod ((polynomial_rings_eq_lem_4406 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := complex_analytic_exists_lem_82 fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (polynomial_rings_eq_lem_4406 β hβ)
    obtain ⟨M, hM⟩ := (mvpoly_poly_eq_lem_1986.image C).bddAbove
    refine ⟨|M|, fun u u1 core_arithmetic_eq_lem_20322 v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := polynomial_rings_eq_lem_3516 u (by linarith) v core_arithmetic_eq_lem_15176
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 core_arithmetic_eq_lem_20322).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem complex_analytic_eq_lem_732 : IsComplexAnalyticEqPred68 := by
  intro core_arithmetic_eq_lem_7086 val_fld_3594 linear_recurrence_eq_lem_500 fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, h_exp_le_hyp_16⟩ := combinatorics_graph_prop_of_mvpoly_poly_lem_144 derivDef_38 linear_recurrence_eq_lem_500 h (val_prod_le_lem S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := analytic_mem_of_mvpoly_poly_lem_4 hS hF hw
    refine ⟨r, hr, _, mvpoly_poly_eq_lem_1986.image _, ?_, ?_, polynomial_rings_eq_lem_3516⟩
    · obtain ⟨q, hq⟩ := core_arithmetic_eq_lem_7086 G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ val_prod_le_lem S φ w := ⟨q, hq, rfl⟩
      rw [polynomial_rings_eq_lem_3516 w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have sqrtNormIntegralDef : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((polynomial_rings_eq_lem_4406 σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((polynomial_rings_eq_lem_4406 σ hσ).2 _ ht)) (sqrtNormIntegralDef.restrictScalars (𝕜 := ℝ)), hL _ t sqrtNormIntegralDef
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (polynomial_rings_eq_lem_4406 σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := complex_analytic_exists_lem_82 fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (polynomial_rings_eq_lem_4406 β hβ) ε hε
      obtain ⟨M, hM⟩ := (mvpoly_poly_eq_lem_1986.image Y).bddAbove
      refine ⟨max M 1, fun u u1 core_arithmetic_eq_lem_20322 v core_arithmetic_eq_lem_15176 => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := polynomial_rings_eq_lem_3516 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans core_arithmetic_eq_lem_20322)) v core_arithmetic_eq_lem_15176
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans core_arithmetic_eq_lem_20322))) _ hw
  obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := analytic_mem_of_mvpoly_poly_lem_4 hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((generic isOpen_ball mvpoly_poly_eq_lem_1986.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := mvpoly_poly_eq_lem_1986.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((polynomial_rings_eq_lem_4406 σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((polynomial_rings_eq_lem_4406 σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := h_exp_le_hyp_16 y a3
    rw [polynomial_rings_eq_lem_3516 y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (mvpoly_poly_eq_lem_1986.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := val_fld_3594 G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((polynomial_rings_eq_lem_4406 σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(polynomial_rings_eq_lem_4406 σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end OptimalSubvarieties.MatrixLinearNs1428.P
