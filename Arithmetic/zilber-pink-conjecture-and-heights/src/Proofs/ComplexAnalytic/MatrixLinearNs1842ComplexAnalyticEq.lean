import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticMem
import Proofs.ComplexAnalytic.ComplexAnalyticNs108AnalyticAbsEq
import Proofs.ComplexAnalytic.MatrixLinearNs1842MvpolyPolyStruct310
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

section
variable (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e] {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
section
variable {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} (hc : AnalyticMvpolyPolyStruct h S Γ)
include h_step_hyp_16924 hc
theorem complex_analytic_eq_lem_646 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {γ : IsMultiplicativeSpectrumPoint G} (hγ : γ ∈ Γ) {σ : E → TensorLiouvilleUltraNs G e} {x : E}
    {w : d → ℂ} (hσ : AnalyticAt ℂ σ x) (hx : (w, σ x) ∈ S) : AnalyticAt ℂ (fun y => IsAbsEqPred26 γ (σ y)) x :=
  (((h_step_hyp_16924 G (σ x).1).2 γ ((hc.mem _ hx).2 γ hγ)).1.comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)
theorem complex_analytic_eq_lem_104 (γ : IsMultiplicativeSpectrumPoint G) {δ : IsMultiplicativeSpectrumPoint G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : TensorLiouvilleUltraNs G e} (hq : (w, q) ∈ S) :
    IsAbsEqPred26 (γ * δ) q = IsAbsEqPred26 γ (IsAbsEqPred26 δ q) := by
  rw [IsAbsEqPred26, IsAbsEqPred26, IsAbsEqPred26, (((h_step_hyp_16924 G q.1).2 δ ((hc.mem _ hq).2 δ hδ)).2.2.2 γ).2]
omit hc [Fintype e] in
theorem complex_analytic_mem_lem_62 (q : TensorLiouvilleUltraNs G e) : IsAbsEqPred26 1 q = q := by rw [IsAbsEqPred26, (h_step_hyp_16924 G q.1).1]
theorem analytic_exists_lem {δ : IsMultiplicativeSpectrumPoint G} (hδ : δ ∈ Γ) {w : d → ℂ} {q : TensorLiouvilleUltraNs G e} (hq : (w, q) ∈ S) : IsAbsEqPred26 δ⁻¹ (IsAbsEqPred26 δ q) = q := by
  rw [← complex_analytic_eq_lem_104 h_step_hyp_16924 hc _ hδ hq, inv_mul_cancel, complex_analytic_mem_lem_62 h_step_hyp_16924]
theorem analytic_mem_lem_6 {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs G e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => IsAbsEqPred26 γ (σ x), fun x hx => complex_analytic_eq_lem_646 h_step_hyp_16924 hc hγ ((h1 σ hσ).1 x hx) ((h1 σ hσ).2 x hx),
    fun x hx => hc.schemes_curves_eq_lem_248 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem complex_analytic_prop_of_mvpoly_poly_lem_18 (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (h_step_hyp_28986 : MvpolyPolyStruct50) (h_step_hyp_27110 : MvpolyPolyAbsStruct36) (h_step_hyp_16652 : MvpolyPolyContStruct6) {D : MvPolynomial d ℂ} {b o : d → ℂ}
    (hS : IsPreconnected S) (hD : ∀ o, eval o D ≠ 0 → ConvexMeasureNs2124 h b o) (ho : eval o D ≠ 0) (q q' : TensorLiouvilleUltraNs G e)
    (hq : (b, q) ∈ S) (hq' : (b, q') ∈ S) : JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q') := by
  have IsNormLePred22 : ComplexAnalyticNs108.ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 G d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := IsNormLePred22.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs G e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := analytic_mem_lem_6 h_step_hyp_16924 hc (IsNormLePred22.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let CoreArithmeticTypeclass2 : WittSubspaceNs134 G d e → TensorLiouvilleUltraNs G e → Prop := fun p witt_subspace_eq_lem_336 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (matrix_linear_eventually_lem_124 S b (p'.1 - b) Set.univ) (1, p'.2) (0, witt_subspace_eq_lem_336)
  have A1 : ∀ p ∈ S, ∃ witt_subspace_eq_lem_336, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_eq_lem_23628⟩ := h_step_hyp_16652 d _ h S b p.1 r σ IsNormLePred22 hb hr h1 h2
    refine ⟨witt_subspace_eq_lem_336, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually core_arithmetic_eq_lem_23628] with p' a1 a2
    rwa [a1] at a2
  have MatrixLinearNs2338 : ∀ p ∈ S, ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182) := by
    intro p hp witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_hyp_27110 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_hyp_28986 d _ h D S b witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 IsNormLePred22 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have MatrixLinearNs224 : ∀ q, (b, q) ∈ S → CoreArithmeticTypeclass2 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : matrix_linear_eq_lem_80, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, CoreArithmeticTypeclass2 p witt_subspace_eq_lem_336 → CoreArithmeticTypeclass2 p' core_arithmetic_exists_lem_182 → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, witt_subspace_eq_lem_336) (0, core_arithmetic_exists_lem_182))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => ?_) (fun x y _ _ h1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (MatrixLinearNs224 q hq) (MatrixLinearNs224 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 a1 a2
    exact (MatrixLinearNs2338 x hx _ _ a1 h0).trans (MatrixLinearNs2338 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem lin_indep_submodule_exists_lem_2 (matrix_linear_eq_lem_2406 : IsNormMemPred2) {f : complexAnalyticDef_90 G → complexAnalyticDef_90 G'} {π : Γ →* IsMultiplicativeSpectrumPoint G'} {R : ℝ} (hf : MvpolyPolyStruct310 S Γ f π R) {b : d → ℂ}
    (hb : eval b h ≠ 0) (hR : ‖b‖ + 1 ≤ R) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
      ∃ q', (b, q') ∈ S ∧ ∀ γ ∈ Γ, ∀ (G'' : ℕ) (F : complexAnalyticDef_90 G' → complexAnalyticDef_90 G''), AnalyticOnNhd ℂ F (ArtinGaloisNs2080 G') →
        Set.MapsTo F (ArtinGaloisNs2080 G') (ArtinGaloisNs2080 G'') → Eqv 3 (sym (F (f (IsAbsEqPred26 γ q').1))) (sym (F (f (IsAbsEqPred26 γ q).1))) := by
  obtain ⟨r, hr, H⟩ := analytic_mem_lem_6 h_step_hyp_16924 hc hb
  have m1 := min_le_left r 1
  have log_sum_prod_exists_lem := min_le_right r 1
  refine ⟨min r 1 / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, core_arithmetic_prop_lem_2620, e0⟩ := H _ hq (ball_subset_ball (by linarith) hw)
  have h_ne_zero_hyp_608 : ∀ t ∈ ball (0 : ℂ) 2, ‖t • (w - b)‖ < min r 1 := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < min r 1 / 2 := by rwa [mem_ball, dist_eq_norm] at hw
    rw [norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact (h_ne_zero_hyp_608 t ht).trans_le m1
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  refine ⟨σ b, core_arithmetic_prop_lem_2620 b (mem_ball_self hr), fun γ hγ G'' F hF hF' => ?_⟩
  have h2 : AnalyticOnNhd ℂ (fun t : ℂ => IsAbsEqPred26 γ (σ (b + t • (w - b)))) (ball 0 2) := fun t ht =>
    complex_analytic_eq_lem_646 h_step_hyp_16924 hc hγ (h1 t ht) (core_arithmetic_prop_lem_2620 _ (hl t ht))
  have h3 : ∀ t ∈ ball (0 : ℂ) 2, f (IsAbsEqPred26 γ (σ (b + t • (w - b)))).1 ∈ ArtinGaloisNs2080 G' := fun t ht =>
    hf.mem (b + t • (w - b), IsAbsEqPred26 γ (σ (b + t • (w - b)))) (hc.schemes_curves_eq_lem_248 γ hγ _ (core_arithmetic_prop_lem_2620 _ (hl t ht)))
      ((norm_add_le _ _).trans (by linarith [h_ne_zero_hyp_608 t ht]))
  have h_step_hyp_7150 : MatrixLinearNs2678.IsAnalyticLtPred ⟨0, 2, fun t => F (f (IsAbsEqPred26 γ (σ (b + t • (w - b)))).1)⟩ :=
    ⟨two_pos, hF.comp (hf.matrix_linear_eq_lem_6810.comp (analytic_eq_lem_42 h2) (Set.mapsTo_univ _ _)) h3, fun t ht => hF' (h3 t ht)⟩
  have := matrix_linear_eq_lem_2406 G'' _ h_step_hyp_7150 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  have e1 : σ w = q := e0
  rw [← e1]
  norm_num at this
  exact this

theorem complex_analytic_prop_lem_68 (uniq : IsMvpolyPolyContMemPred) (lift : IsCoreArithmeticExistsPred514) (b o : d → ℂ) (hP : (polynomial_rings_eq_lem_776 h b o).Finite) (hn : (polynomial_rings_eq_lem_776 h b o).Nonempty) :
    ∃ σ : ℂ × TensorLiouvilleUltraNs G e → ℂ → TensorLiouvilleUltraNs G e, let P := polynomial_rings_eq_lem_776 h b o
    let r : ℂ × TensorLiouvilleUltraNs G e → ℂ × TensorLiouvilleUltraNs G e → Prop := fun p q => CoreArithmeticNs586 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) ∧
        ∀ γ ∈ Γ, r (p.1, IsAbsEqPred26 γ p.2) (q.1, IsAbsEqPred26 γ q.2)) ∧ AnalyticOnNhd ℂ (σ p) (ball p.1 (infDist p.1 P)) ∧
      ∀ γ ∈ Γ, Set.EqOn (σ (p.1, IsAbsEqPred26 γ p.2)) (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P))) ∧
    ∀ A p q, JoinedIn (matrix_linear_eventually_lem_124 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) p q := by
  have hnot : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, p.1 ∉ polynomial_rings_eq_lem_776 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, 0 < infDist p.1 (polynomial_rings_eq_lem_776 h b o) := fun p hp => norm_le_lem_1182 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∃ β : ℂ → TensorLiouvilleUltraNs G e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (polynomial_rings_eq_lem_776 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift G d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P r
  have coreArithmeticDef_224 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → q ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.complex_analytic_mem_lem_6 hP hn)⟩
  have agree : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := coreArithmeticDef_224 p hp q hr
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.complex_analytic_mem_lem_6 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have IsMatrixSumEqPred2 : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).complex_analytic_mem_lem_6 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ, (p.1, IsAbsEqPred26 γ p.2) ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.schemes_curves_eq_lem_248 γ hγ _ hp.2⟩
  have inv : ∀ p ∈ matrix_linear_eventually_lem_124 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, IsAbsEqPred26 γ p.2)) (fun t => IsAbsEqPred26 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    uniq G d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn
      (fun t ht => (complex_analytic_eq_lem_646 h_step_hyp_16924 hc hγ (h1 p hp t ht) (h3 p hp t ht)).continuousAt.continuousWithinAt)
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.schemes_curves_eq_lem_248 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (IsAbsEqPred26 γ) (h2 p hp).symm))
  refine ⟨fun p hp => ⟨⟨polynomial_rings_prop_of_norm_lem_10 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨IsMatrixSumEqPred2 p hp q hr, agree p hp q hr,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.complex_analytic_mem_lem_6 hP hn)).trans (congrArg (IsAbsEqPred26 γ) hr.2)⟩⟩, h1 p hp, inv p hp⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  rintro A p q ⟨c, abs_eq_lem_1044⟩
  have hu : ∀ t, c t ∈ matrix_linear_eventually_lem_124 S b o Set.univ := fun t => ⟨trivial, (abs_eq_lem_1044 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : matrix_linear_eq_lem_80 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ matrix_linear_eventually_lem_124 S b o A ∧ y ∈ matrix_linear_eventually_lem_124 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    matrix_linear_eq_lem_12938.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have complex_analytic_eq_lem_858 := polynomial_rings_prop_of_norm_lem_10 hP hn (hnot _ (hu s)) mvpoly_poly_eq_lem_1986.le
  have hr : r (c s) (c t) :=
    ⟨complex_analytic_eq_lem_858, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (complex_analytic_eq_lem_858.complex_analytic_mem_lem_6 hP hn), polynomial_rings_eq_lem_3516⟩ ⟨(hu t).2, polynomial_rings_eq_lem_4406⟩ rfl)⟩
  exact ⟨.single ⟨hr, abs_eq_lem_1044 s, abs_eq_lem_1044 t⟩, .single ⟨IsMatrixSumEqPred2 _ (hu s) _ hr, abs_eq_lem_1044 t, abs_eq_lem_1044 s⟩⟩

@[reducible] def complexAnalyticDef_146 (b o : d → ℂ) : MulAction Γ (matrix_linear_eventually_lem_124 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, IsAbsEqPred26 γ.1 x.1.2), trivial, hc.schemes_curves_eq_lem_248 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, IsAbsEqPred26 1 x.1.2) = x.1 by rw [complex_analytic_mem_lem_62 h_step_hyp_16924])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, IsAbsEqPred26 (γ.1 * δ.1) x.1.2) = (x.1.1, IsAbsEqPred26 γ.1 (IsAbsEqPred26 δ.1 x.1.2)) by
    rw [complex_analytic_eq_lem_104 h_step_hyp_16924 hc _ δ.2 x.2.2])
end

include h_step_hyp_16924 in
theorem polynomial_rings_prop_lem_342 (analytic_eq_lem_38 : MatrixLinearNs1428.IsMvpolyPolyAnalyticExistsPred2) (uniq : IsMvpolyPolyContMemPred) {h : MvPolynomial (Option d) ℂ} {S : Set (WittSubspaceNs134 G (Option d) e)}
    (hc : AnalyticMvpolyPolyStruct h S Γ) {X r : ℝ} {y : d → ℂ} (hO : IsCardExistsPred20 X S Γ) (coeff_ne_zero_of_val_lem : ∀ u ∈ MatrixLinearNs4, eval (convex_measure_eq_lem_4730 r y u) h ≠ 0) :
    (∀ u ∈ MatrixLinearNs4, ∀ q, (convex_measure_eq_lem_4730 r y u, q) ∈ S → ∃ β, MatrixLinearNs118 S r y β ∧ β u = q) ∧
    ∀ β, MatrixLinearNs118 S r y β → (∀ β', MatrixLinearNs118 S r y β' → ∀ γ ∈ Γ, β' I = IsAbsEqPred26 γ (β I) → ∀ u ∈ MatrixLinearNs4, β' u = IsAbsEqPred26 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u) := by
  classical
  have hact : ∀ β, MatrixLinearNs118 S r y β → ∀ γ ∈ Γ, MatrixLinearNs118 S r y fun u => IsAbsEqPred26 γ (β u) := fun β hβ γ hγ =>
    ⟨fun u hu => complex_analytic_eq_lem_646 h_step_hyp_16924 hc hγ (hβ.1 u hu) (hβ.2 u hu), fun u hu => hc.schemes_curves_eq_lem_248 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', MatrixLinearNs118 S r y β → MatrixLinearNs118 S r y β' → ∀ u ∈ MatrixLinearNs4, β u = β' u → Set.EqOn β β' MatrixLinearNs4 :=
    fun β β' h1 h2 => uniq G _ e h S Γ hc ℂ MatrixLinearNs4 (convex_measure_eq_lem_4730 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_abs_eq_lem r y MatrixLinearNs4).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I analytic_mem_lem_2 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_eq_lem_38 G _ e h S Γ hc _ (analytic_abs_eq_lem r y MatrixLinearNs4) coeff_ne_zero_of_val_lem u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, core_arithmetic_eq_lem_7230⟩ := hO (convex_measure_eq_lem_4730 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, IsAbsEqPred26 γ (β (I + j)) ∈ T := fun j =>
    core_arithmetic_eq_lem_7230 _ (by rw [← abs_mem_lem_12 r y I j]; exact hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => complex_analytic_mem_lem_108 u hu m,
      fun u hu => by rw [← abs_mem_lem_12 r y u m]; exact hβ.2 _ (complex_analytic_mem_lem_108 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j) ?_
    rw [complex_analytic_eq_lem_104 h_step_hyp_16924 hc _ (hγ _) (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 j)), e0, analytic_exists_lem h_step_hyp_16924 hc (hγ _) (hβ.2 _ (complex_analytic_mem_lem_108 _ analytic_mem_lem_2 _)),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → IsAbsEqPred26 (γ j) (β (I + j)) = IsAbsEqPred26 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ MatrixLinearNs4, β (u + m) = IsAbsEqPred26 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => IsAbsEqPred26 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end

theorem mvpoly_poly_exp_le_lem_12 (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (complex_analytic_eq_lem_944 : MatrixLinearNs1428.IsMvpolyPolyAbsNeZeroPred4) (uniq : IsMvpolyPolyContMemPred) (artin_galois_eq_lem_6632 : IsCoreArithmeticExistsPred514) (move : PolynomialRingsStruct36) (two : MeasurableExpNormStruct) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (ch : PolynomialRingsMapsNs) :
    ∃ C : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (WittSubspaceNs134 G d e)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : complexAnalyticDef_90 G → complexAnalyticDef_90 G') (π : Γ →* IsMultiplicativeSpectrumPoint G'),
    AnalyticMvpolyPolyStruct h S Γ → MvpolyPolyStruct310 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (polynomial_rings_eq_lem_776 h b o).Finite → (polynomial_rings_eq_lem_776 h b o).Nonempty →
    IsMvpolyPolyNormEqZeroPred (polynomial_rings_eq_lem_776 h b o) ρ → 1 ≤ Y → ((polynomial_rings_eq_lem_776 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → IsCardExistsPred20 Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_linear_eventually_lem_124 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → TensorLiouvilleUltraNs G e) (a : MatrixLinearNs2678 G') (k : ℕ), a.IsAnalyticLtPred ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | CoreArithmeticNs908 MatrixLinearNs42 k a (a.map (complexAnalyticDef_36 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', CoreArithmeticNs908 MatrixLinearNs42 k a a' ∧ a'.β a'.c = complexAnalyticDef_36 (π γ) (f q.1) := by
  classical
  obtain ⟨C, two⟩ := two
  refine ⟨6 * C + 11, fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_le_hyp_15186 hρ h_step_hyp_10712 ⟨q₀, hq₀⟩ hj => ?_⟩
  have IsNormLePred22 : ComplexAnalyticNs108.ConvexMeasureNs1758 h S := ⟨fun p hp => (hc.mem p hp).1, complex_analytic_eq_lem_944 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := complex_analytic_prop_lem_68 h_step_hyp_16924 hc uniq artin_galois_eq_lem_6632 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_linear_eventually_lem_124 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_linear_eventually_lem_124]
  let act := complexAnalyticDef_146 h_step_hyp_16924 hc b o
  let el : matrix_linear_eventually_lem_124 S b o Set.univ → MatrixLinearNs2678 G' := fun p => ⟨p.1.1, infDist p.1.1 (polynomial_rings_eq_lem_776 h b o), fun t => f (σ p.1 t).1⟩
  let r : matrix_linear_eventually_lem_124 S b o Set.univ → matrix_linear_eventually_lem_124 S b o Set.univ → Prop := fun p q =>
    CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_linear_eventually_lem_124 S b o Set.univ) s, CoreArithmeticNs908 (CoreArithmeticNs586 (polynomial_rings_eq_lem_776 h b o)) k x.1.1 s →
      ∃ y : matrix_linear_eventually_lem_124 S b o Set.univ, y.1.1 = s ∧ CoreArithmeticNs908 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, combinatorics_graph_iff_lem_272.1 hs, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.complex_analytic_mem_lem_6 hP hn)⟩, rfl, combinatorics_graph_iff_lem_448.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, val_fld_5822, -, val_fld_5644⟩ := h_step_hyp_10712 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_linear_eventually_lem_124 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) val_fld_5822, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_linear_eventually_lem_124 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := matrix_linear_le_lem_2338 Γ (matrix_linear_eventually_lem_124 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ IsConvexMeasureLePred100 (polynomial_rings_eq_lem_776 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_le_hyp_15186 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' IsNormLePred22 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := val_fld_5644 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have polynomial_rings_le_lem_1128 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨CoreArithmeticNs3954, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (polynomial_rings_eq_lem_776 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have MatrixLinearNs996 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (polynomial_rings_eq_lem_776 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : matrix_linear_eventually_lem_124 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).IsAnalyticLtPred := fun x hx =>
    ⟨norm_le_lem_1182 hP hn (H1 _ x.2).1.1.1, hf.matrix_linear_eq_lem_6810.comp (analytic_eq_lem_42 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, CoreArithmeticNs908 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ CoreArithmeticNs908 MatrixLinearNs42 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← combinatorics_graph_iff_lem_272.1 hy]; exact ⟨by simpa using MatrixLinearNs996, combinatorics_graph_iff_lem_272.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := combinatorics_graph_iff_lem_448.1 hy
      obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := ih (by omega) x a1
      have polynomial_rings_le_lem_1056 := (lipschitz_infDist_pt (polynomial_rings_eq_lem_776 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at polynomial_rings_le_lem_1056
      have polynomial_rings_exists_lem_148 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have mvpoly_poly_eq_lem_1986 := a2.1.2.2
        have polynomial_rings_eq_lem_4406 := min_le_left (infDist x.1.1 (polynomial_rings_eq_lem_776 h b o)) (infDist y.1.1 (polynomial_rings_eq_lem_776 h b o))
        have polynomial_rings_eq_lem_3516 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at polynomial_rings_eq_lem_3516
        have polynomial_rings_exists_lem_690 : 0 ≤ infDist x.1.1 (polynomial_rings_eq_lem_776 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 polynomial_rings_le_lem_1056).1, norm_nonneg x.1.1]
      exact ⟨polynomial_rings_exists_lem_148, combinatorics_graph_iff_lem_448.2 ⟨_, polynomial_rings_le_lem_1128, ok x (a3.trans (up k (by omega))), ok y (polynomial_rings_exists_lem_148.trans (up _ hk)), a2.1.2.2, polynomial_rings_le_lem_1056,
        fun t ht => congrArg (fun q : TensorLiouvilleUltraNs G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, CoreArithmeticNs908 r K f₀ (γ • x) → CoreArithmeticNs908 MatrixLinearNs42 (K + 1) (el f₀) ((el x).map (complexAnalyticDef_36 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine combinatorics_graph_iff_lem_448.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.zmod_eq_lem_226 γ _ ((H1 _ x.2).2.1 t ht)
    have polynomial_rings_le_lem_1128 : σ (x.1.1, IsAbsEqPred26 γ.1 x.1.2) t = IsAbsEqPred26 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, IsAbsEqPred26 γ.1 x.1.2) t).1 = complexAnalyticDef_36 (π γ) (f (σ x.1 t).1)
    rw [polynomial_rings_le_lem_1128]
    exact a3
  have WittSubspaceWeightNs10 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := MatrixLinearNs996.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ WittSubspaceWeightNs10, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ WittSubspaceWeightNs10 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (CoreArithmeticNs3954.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : TensorLiouvilleUltraNs G e => complexAnalyticDef_36 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

end OptimalSubvarieties.MatrixLinearNs1842
