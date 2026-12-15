import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.H
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric

variable {g : CoreArithmeticNs1034} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 g d e)}
  {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}

omit [Fintype d] in
theorem complex_analytic_prop_of_det_lem (j : IsComplexAnalyticEqPred162) (γ : IsMultiplicativeSpectrumPoint g) {q : TensorLiouvilleUltraNs g e} (hq : IsAnalyticLtPred γ q.1) :
    AnalyticAt ℂ (IsAbsEqPred26 (e := e) γ) q :=
  (AnalyticAt.comp (f := fun q : TensorLiouvilleUltraNs g e => q.1) ((j g q.1).2 γ hq).1 analyticAt_fst).prod analyticAt_snd

omit [Fintype d] [Fintype e] in
theorem complex_analytic_eq_lem_780 (j : IsComplexAnalyticEqPred162) (γ' γ : IsMultiplicativeSpectrumPoint g) {q : TensorLiouvilleUltraNs g e} (hq : IsAnalyticLtPred γ q.1) :
    IsAbsEqPred26 (γ' * γ) q = IsAbsEqPred26 γ' (IsAbsEqPred26 γ q) := Prod.ext (((j g q.1).2 γ hq).2.2.2 γ').2 rfl

omit [Fintype d] [Fintype e] in
theorem complex_analytic_mem_lem_152 (j : IsComplexAnalyticEqPred162) (q : TensorLiouvilleUltraNs g e) : IsAbsEqPred26 1 q = q := Prod.ext (j g q.1).1 rfl

def CoreArithmeticStepNs2 (S : Set (WittSubspaceNs134 g d e)) (D : Set (d → ℂ)) (σ : (d → ℂ) → TensorLiouvilleUltraNs g e) : Prop :=
  AnalyticOnNhd ℂ σ D ∧ ∀ w ∈ D, (w, σ w) ∈ S

theorem CoreArithmeticStepNs2.arithmeticAction (j : IsComplexAnalyticEqPred162) (hc : AnalyticMvpolyPolyStruct h S Γ) {D : Set (d → ℂ)} {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} (hσ : CoreArithmeticStepNs2 S D σ)
    {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ Γ) : CoreArithmeticStepNs2 S D fun w => IsAbsEqPred26 γ (σ w) :=
  ⟨fun w hw => AnalyticAt.comp (f := σ) (complex_analytic_prop_of_det_lem j γ ((hc.mem _ (hσ.2 w hw)).2 γ hγ)) (hσ.1 w hw),
    fun w hw => hc.schemes_curves_eq_lem_248 γ hγ _ (hσ.2 w hw)⟩

theorem complex_analytic_exists_of_mvpoly_poly_lem (j : IsComplexAnalyticEqPred162) (hc : AnalyticMvpolyPolyStruct h S Γ) {polynomial_rings_lt_lem_158 : d → ℂ} (h0 : MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball polynomial_rings_lt_lem_158 r → ∃ σ, CoreArithmeticStepNs2 S (ball polynomial_rings_lt_lem_158 r) σ ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, hB, hp⟩ := hc.loc polynomial_rings_lt_lem_158 h0
  refine ⟨r, hr, fun p hS hb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, h1⟩ := hp p hS hb
  exact ⟨_, CoreArithmeticStepNs2.arithmeticAction j hc (hB σ hσ) hγ, h1.symm⟩

theorem matrix_linear_prop_lem_2 (hc : AnalyticMvpolyPolyStruct h S Γ) {w : d → ℂ} {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} (hσ : ContinuousAt σ w)
    (hS : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S) : ∀ᶠ p in 𝓝 (w, σ w), p ∈ S → σ p.1 = p.2 := by
  obtain ⟨W, hW, hi⟩ := hc.inj _ hS.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 w, (y, σ y) ∈ S ∩ W :=
    hS.and ((continuousAt_id.prodMk hσ).eventually (p := fun p => p ∈ W) hW)
  have h2 : Tendsto (fun p : WittSubspaceNs134 g d e => p.1) (𝓝 (w, σ w)) (𝓝 w) := continuousAt_fst
  filter_upwards [hW, h2.eventually h1] with p hp hp' hpS
  exact congrArg Prod.snd (hi hp' ⟨hpS, hp⟩ rfl)

theorem CoreArithmeticStepNs2.matrix_linear_prop_lem_2 (hc : AnalyticMvpolyPolyStruct h S Γ) {D : Set (d → ℂ)} (hD : IsOpen D) {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} (hσ : CoreArithmeticStepNs2 S D σ)
    {p : WittSubspaceNs134 g d e} (hw : p.1 ∈ D) (hp : σ p.1 = p.2) : ∀ᶠ q in 𝓝 p, q ∈ S → q.1 ∈ D ∧ σ q.1 = q.2 := by
  have h1 := H.matrix_linear_prop_lem_2 hc (hσ.1 _ hw).continuousAt (Filter.mem_of_superset (hD.mem_nhds hw) hσ.2)
  rw [hp] at h1
  filter_upwards [h1, (hD.preimage continuous_fst).mem_nhds hw] with q h2 h3 h4
  exact ⟨h3, h2 h4⟩

theorem CoreArithmeticStepNs2.matrix_linear_eq_of_mvpoly_poly_lem_8 (hc : AnalyticMvpolyPolyStruct h S Γ) {polynomial_rings_lt_lem_158 : d → ℂ} {r : ℝ} {σ σ' : (d → ℂ) → TensorLiouvilleUltraNs g e} (hσ : CoreArithmeticStepNs2 S (ball polynomial_rings_lt_lem_158 r) σ)
    (hσ' : CoreArithmeticStepNs2 S (ball polynomial_rings_lt_lem_158 r) σ') {w : d → ℂ} (hw : w ∈ ball polynomial_rings_lt_lem_158 r) (he : σ w = σ' w) :
    Set.EqOn σ σ' (ball polynomial_rings_lt_lem_158 r) := by
  refine hσ.1.eqOn_of_preconnected_of_eventuallyEq hσ'.1 (convex_ball polynomial_rings_lt_lem_158 r).isPreconnected hw ?_
  have h1 := (continuousAt_id.prodMk (hσ'.1 w hw).continuousAt).eventually
    (hσ.matrix_linear_prop_lem_2 hc isOpen_ball (p := (w, σ' w)) hw he)
  filter_upwards [h1, isOpen_ball.mem_nhds hw] with y h2 h3
  exact (h2 (hσ'.2 y h3)).2

theorem complex_analytic_eq_lem_596 : IsComplexAnalyticEqPred244 := by
  intro j g d e _ _ h S Γ hc polynomial_rings_lt_lem_158 h0
  obtain ⟨r, hr, hp⟩ := complex_analytic_exists_of_mvpoly_poly_lem j hc h0
  have hm := mem_ball_self (x := polynomial_rings_lt_lem_158) hr
  by_cases coeff_ne_zero_of_val_lem : ∃ q, (polynomial_rings_lt_lem_158, q) ∈ S
  swap
  · refine (IsEvenlyCovered.of_preimage_eq_empty Empty (ball_mem_nhds polynomial_rings_lt_lem_158 hr) ?_).to_isEvenlyCovered_preimage
    refine Set.eq_empty_of_forall_notMem fun p hb => coeff_ne_zero_of_val_lem ?_
    obtain ⟨σ, hσ, -⟩ := hp p.1 p.2 hb
    exact ⟨_, hσ.2 _ hm⟩
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨ι, v, core_arithmetic_eq_lem_15176, hi, hs⟩ : ∃ (ι : Type) (v : ι → TensorLiouvilleUltraNs g e), (∀ i, (polynomial_rings_lt_lem_158, v i) ∈ S) ∧ Function.Injective v ∧
      ∀ q, (polynomial_rings_lt_lem_158, q) ∈ S → ∃ i, v i = q :=
    ⟨{q // (polynomial_rings_lt_lem_158, q) ∈ S}, Subtype.val, fun i => i.2, Subtype.val_injective, fun q hq => ⟨⟨q, hq⟩, rfl⟩⟩
  choose σ hσ h_le_hyp_11494 using fun i => hp _ (core_arithmetic_eq_lem_15176 i) hm
  letI : TopologicalSpace ι := ⊥
  haveI : DiscreteTopology ι := ⟨rfl⟩
  haveI : Nonempty ι := ⟨(hs q0 polynomial_rings_eq_lem_1442).choose⟩
  haveI : Nonempty ((d → ℂ) → S) := ⟨fun _ => ⟨_, polynomial_rings_eq_lem_1442⟩⟩
  refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun p : S => p.1.1)
    (fun i => {p : S | p.1.1 ∈ ball polynomial_rings_lt_lem_158 r ∧ σ i p.1.1 = p.1.2}) (ball polynomial_rings_lt_lem_158 r) isOpen_ball ?_ ?_ ?_ ?_ ?_)
    hm).to_isEvenlyCovered_preimage
  · intro i W hW
    refine ⟨fun ho => (ho.preimage (by fun_prop)).inter (isOpen_iff_mem_nhds.2 fun p hp' => ?_),
      fun ho => isOpen_iff_mem_nhds.2 fun w hw => ?_⟩
    · exact (continuous_subtype_val.continuousAt.eventually ((hσ i).matrix_linear_prop_lem_2 hc isOpen_ball hp'.1 hp'.2)).mono
        fun q hq => hq q.2
    · obtain ⟨O, hO, h_eq_hyp_4800⟩ := isOpen_induced_iff.1 ho
      have h1 : (w, σ i w) ∈ O := by
        have : (⟨_, (hσ i).2 w (hW hw)⟩ : S) ∈ Subtype.val ⁻¹' O := h_eq_hyp_4800 ▸ ⟨hw, hW hw, rfl⟩
        exact this
      filter_upwards [(continuousAt_id.prodMk ((hσ i).1 w (hW hw)).continuousAt).eventually
        (p := fun p => p ∈ O) (hO.mem_nhds h1), isOpen_ball.mem_nhds (hW hw)] with y h2 h3
      have : (⟨_, (hσ i).2 y h3⟩ : S) ∈ Subtype.val ⁻¹' O := h2
      rw [h_eq_hyp_4800] at this
      exact this.1
  · intro i p hp' q hq hpq
    refine Subtype.ext (Prod.ext hpq ?_)
    rw [← hp'.2, ← hq.2]
    exact congrArg _ hpq
  · intro i w hw
    exact ⟨⟨_, (hσ i).2 w hw⟩, ⟨hw, rfl⟩, rfl⟩
  · intro i k hik
    refine Set.disjoint_left.2 fun p h1 h2 => hik (hi ?_)
    exact (h_le_hyp_11494 i).symm.trans (((hσ i).matrix_linear_eq_of_mvpoly_poly_lem_8 hc (hσ k) h1.1 (h1.2.trans h2.2.symm) hm).trans (h_le_hyp_11494 k))
  · intro p hb
    obtain ⟨τ, hτ, h1⟩ := hp p.1 p.2 hb
    obtain ⟨i, h2⟩ := hs _ (hτ.2 _ hm)
    exact Set.mem_iUnion.2 ⟨i, hb, ((hσ i).matrix_linear_eq_of_mvpoly_poly_lem_8 hc hτ hm ((h_le_hyp_11494 i).trans h2) hb).trans h1⟩

theorem convex_eq_lem_26 : Convex ℝ MatrixLinearNs4 := convex_halfSpace_im_gt 0
theorem complex_analytic_eq_lem_402 : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const continuous_im

theorem complex_analytic_eq_lem_842 : IsComplexAnalyticEqPred238 := by
  intro j complex_analytic_eq_lem_944 g d e _ _ h S Γ hc f hf coeff_ne_zero_of_val_lem u0 hu0 q hq
  classical
  haveI := convex_eq_lem_26.contractibleSpace ⟨u0, hu0⟩
  haveI := convex_eq_lem_26.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, -⟩ := (complex_analytic_eq_lem_944 g d e h S Γ hc).existsUnique_continuousMap_lifts
    (⟨MatrixLinearNs4.restrict f, hf.continuousOn.restrict⟩ : C(MatrixLinearNs4, d → ℂ)) (a₀ := ⟨u0, hu0⟩) (e₀ := ⟨_, hq⟩) rfl
    fun a => coeff_ne_zero_of_val_lem a.1 a.2
  let β : ℂ → TensorLiouvilleUltraNs g e := fun u => if hu : u ∈ MatrixLinearNs4 then (F ⟨u, hu⟩).1.2 else q
  have hβ : ∀ u : MatrixLinearNs4, (f u, β u) = (F u).1 := fun u => Prod.ext (congrFun hF u).symm (dif_pos u.2)
  have hS : ∀ u ∈ MatrixLinearNs4, (f u, β u) ∈ S := fun u hu => (hβ ⟨u, hu⟩).symm ▸ (F ⟨u, hu⟩).2
  have hcont : ContinuousOn (fun u => (f u, β u)) MatrixLinearNs4 :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp F.continuous).congr fun u => (hβ u).symm)
  refine ⟨β, fun u hu => ?_, ?_, hS⟩
  · obtain ⟨r, hr, hp⟩ := complex_analytic_exists_of_mvpoly_poly_lem j hc (coeff_ne_zero_of_val_lem u hu)
    obtain ⟨σ, hσ, h1⟩ := hp _ (hS u hu) (mem_ball_self hr)
    refine (AnalyticAt.comp (f := f) (hσ.1 _ (mem_ball_self hr)) (hf u hu)).congr ?_
    filter_upwards [(hcont.continuousAt (complex_analytic_eq_lem_402.mem_nhds hu)).eventually
      (hσ.matrix_linear_prop_lem_2 hc isOpen_ball (mem_ball_self hr) h1), complex_analytic_eq_lem_402.mem_nhds hu] with y h2 h3
    exact (h2 (hS y h3)).2
  · have := congrArg Prod.snd (hβ ⟨u0, hu0⟩)
    rw [h0] at this
    exact this

theorem complex_analytic_eq_lem_910 : IsComplexAnalyticEqPred226 := by
  intro j g d e _ _ h S Γ hc hconn F hF ⟨polynomial_rings_lt_lem_158, h_step_hyp_7516, h1, h2⟩
  let Z : WittSubspaceNs134 g d e → Prop := fun p => ∀ᶠ q in 𝓝 p, q ∈ S → F q = 0
  have key : ∀ p ∈ S, ∀ᶠ p' in 𝓝[S] p, (Z p ↔ Z p') := fun p hp => by
    obtain ⟨r, hr, hs⟩ := complex_analytic_exists_of_mvpoly_poly_lem j hc (hc.mem p hp).1
    obtain ⟨σ, hσ, h3⟩ := hs p hp (mem_ball_self hr)
    have han : AnalyticOnNhd ℝ (fun w => F (w, σ w)) (ball p.1 r) := fun w hw =>
      AnalyticAt.comp (f := fun w => (w, σ w)) (hF _ (hσ.2 w hw))
        (analyticAt_id.prod (hσ.1 w hw).restrictScalars)
    have IsConvexMeasureExistsPred82 : ∀ q : WittSubspaceNs134 g d e, q.1 ∈ ball p.1 r → σ q.1 = q.2 → (Z q ↔ ∀ w ∈ ball p.1 r, F (w, σ w) = 0) := by
      intro q hq hq'
      refine ⟨fun hz => han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hq ?_,
        fun hz => (hσ.matrix_linear_prop_lem_2 hc isOpen_ball hq hq').mono fun y hy hyS => ?_⟩
      · have h4 : Tendsto (fun w => (w, σ w)) (𝓝 q.1) (𝓝 q) := by
          have := (continuousAt_id.prodMk (hσ.1 _ hq).continuousAt).tendsto
          simp only [id, hq'] at this
          exact this
        filter_upwards [h4.eventually hz, isOpen_ball.mem_nhds hq] with w h5 core_arithmetic_eq_lem_23628
        exact h5 (hσ.2 w core_arithmetic_eq_lem_23628)
      · have := hz _ (hy hyS).1
        rwa [(hy hyS).2] at this
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hσ.matrix_linear_prop_lem_2 hc isOpen_ball (mem_ball_self hr) h3),
      self_mem_nhdsWithin] with q h4 h5
    rw [IsConvexMeasureExistsPred82 p (mem_ball_self hr) h3, IsConvexMeasureExistsPred82 q (h4 h5).1 (h4 h5).2]
  have h0 : Z (polynomial_rings_lt_lem_158, h_step_hyp_7516 polynomial_rings_lt_lem_158) := by
    have h4 : Tendsto (fun p : WittSubspaceNs134 g d e => p.1) (𝓝 (polynomial_rings_lt_lem_158, h_step_hyp_7516 polynomial_rings_lt_lem_158)) (𝓝 polynomial_rings_lt_lem_158) := continuousAt_fst
    filter_upwards [matrix_linear_prop_lem_2 hc h1 (h2.mono fun _ h => h.1), h4.eventually h2] with q h5 core_arithmetic_eq_lem_23628 h7
    have := core_arithmetic_eq_lem_23628.2
    rwa [h5 h7] at this
  intro p hp
  have := hconn.induction₂ (fun p p' => Z p ↔ Z p') key (fun _ _ _ _ _ _ a b => a.trans b)
    (fun _ _ _ _ a => a.symm) h2.self_of_nhds.1 hp
  exact (this.1 h0).self_of_nhds hp

theorem complex_analytic_eq_lem_606 : IsComplexAnalyticEqPred190 := by
  intro val_fld_4472 g d e _ _ h S Γ hc ⟨p, hp⟩ w hw
  have := (val_fld_4472 d h hc.ne).isPreconnected.induction₂ (fun w w' => (∃ q, (w, q) ∈ S) ↔ ∃ q, (w', q) ∈ S)
    (fun w hw => by
      obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc w hw
      have : ∀ y ∈ ball w r, ∀ y' ∈ ball w r, (∃ q, (y, q) ∈ S) → ∃ q, (y', q) ∈ S := by
        rintro y hy y' hy' ⟨q, hq⟩
        obtain ⟨-, -, σ, hσ, -⟩ := hs _ hq hy
        exact ⟨_, (hB σ hσ).2 y' hy'⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hr)] with y hy
      exact ⟨this _ (mem_ball_self hr) _ hy, this _ hy _ (mem_ball_self hr)⟩)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (hc.mem p hp).1 hw
  exact this.1 ⟨p.2, hp⟩

end PureShimura.ComplexAnalyticNs6.H




