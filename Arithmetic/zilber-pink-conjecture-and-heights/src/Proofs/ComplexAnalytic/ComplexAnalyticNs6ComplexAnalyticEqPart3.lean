import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

section
variable {g : CoreArithmeticNs1034} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma complex_analytic_eq_of_mvpoly_poly_lem_34 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => zmodDef_250 P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => zmodDef_250 P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [zmodDef_250, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma complex_analytic_prop_of_det_lem_2 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) {γ : IsMultiplicativeSpectrumPoint g} {q : TensorLiouvilleUltraNs g e}
    (hd : IsAnalyticLtPred γ q.1) : AnalyticAt ℂ (IsAbsEqPred26 (e := e) γ) q :=
  (((matrix_eq_zero_lem_168 g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma complex_analytic_eq_of_det_lem_14 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) {γ : IsMultiplicativeSpectrumPoint g} {q : TensorLiouvilleUltraNs g e}
    (hd : IsAnalyticLtPred γ q.1) : IsAbsEqPred26 γ⁻¹ (IsAbsEqPred26 γ q) = q := by
  have h := (((matrix_eq_zero_lem_168 g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (matrix_eq_zero_lem_168 g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma complex_analytic_prop_lem_110 {U : MatrixLinearNs1134 g m} {Q : ComplexAnalyticNs60 d (m ⊕ e)} {p : WittSubspaceNs134 g d e}
    (hp : p ∈ IsMvpolyPolyAbsEventuallyPred U Q) : CoreArithmeticOneNs U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp
  simpa [hσ] using matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma complex_analytic_prop_lem_122 {U : MatrixLinearNs1134 g m} {Q : ComplexAnalyticNs60 d (m ⊕ e)} {w : d → ℂ} {q : TensorLiouvilleUltraNs g e} {γ : IsMultiplicativeSpectrumPoint g}
    (hγ : γ ∈ U.Γ) (hs : CoreArithmeticOneNs U Q w q) : CoreArithmeticOneNs U Q w (IsAbsEqPred26 γ q) := by
  obtain ⟨hh, h_step_hyp_61992, hP⟩ := hs
  obtain ⟨h_step_hyp_31450, hx⟩ := U.schemes_curves_eq_lem_248 γ hγ q.1 h_step_hyp_61992
  exact ⟨hh, h_step_hyp_31450, fun j => by simpa [IsAbsEqPred26, hx] using hP j⟩

private lemma complex_analytic_mem_of_mvpoly_poly_lem_8 {U : MatrixLinearNs1134 g m} {Q : ComplexAnalyticNs60 d (m ⊕ e)} {polynomial_rings_lt_lem_158 abelianHeightsDef_260 : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} (hσ : AnalyticOnNhd ℂ σ (ball polynomial_rings_lt_lem_158 r))
    (h_step_hyp_61992 : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : abelianHeightsDef_260 ∈ ball polynomial_rings_lt_lem_158 r) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 abelianHeightsDef_260, CoreArithmeticOneNs U Q w (σ w)) :
    ∀ w ∈ ball polynomial_rings_lt_lem_158 r, CoreArithmeticOneNs U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, h_step_hyp_61992 w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => zmodDef_250 (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball polynomial_rings_lt_lem_158 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.matrix_linear_eq_lem_6810 _ (h_step_hyp_61992 w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine complex_analytic_eq_of_mvpoly_poly_lem_34 (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have witt_subspace_eq_zero_lem_174 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball polynomial_rings_lt_lem_158 r).isPreconnected
    hw1 (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw => hw.2.2 j)
  simpa using witt_subspace_eq_zero_lem_174 hw

end

theorem complex_analytic_eq_lem_538 : IsComplexAnalyticEqPred4 := by
  intro matrix_eq_zero_lem_168 _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun polynomial_rings_lt_lem_158 hw0 => ?_, fun p hp => ?_⟩
  · have hs := complex_analytic_prop_lem_110 hp
    exact ⟨hs.1, fun γ hγ => U.schemes_curves_eq_lem_3268 γ hγ _ hs.2.1⟩
  · have hs := complex_analytic_prop_lem_110 hp
    obtain ⟨σ, h_step_hyp_40506, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp
    have hd : IsAnalyticLtPred γ (σ p.1).1 := by
      rw [hσ]; exact U.schemes_curves_eq_lem_3268 γ hγ _ hs.2.1
    exact ⟨fun w => IsAbsEqPred26 γ (σ w), (complex_analytic_prop_of_det_lem_2 matrix_eq_zero_lem_168 hd).comp h_step_hyp_40506, by simp [hσ],
      matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw => complex_analytic_prop_lem_122 hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q polynomial_rings_lt_lem_158 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball polynomial_rings_lt_lem_158 r, CoreArithmeticOneNs U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨h_step_hyp_47648, h_exists_hyp_20⟩, rfl⟩
      refine ⟨(hb b h_step_hyp_47648).1, fun w hw => ⟨b.1, (hb b h_step_hyp_47648).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using h_exists_hyp_20 w' hw'
    · intro p hp hp1
      have hs := complex_analytic_prop_lem_110 hp
      obtain ⟨γ, hγ, b, h_step_hyp_47648, hmem⟩ := hcov p.1 hp1 p.2 hs
      have h_eq_hyp_8352 := (hb b h_step_hyp_47648).2.1
      have h_eq_hyp_9044 := fun w hw => ((hb b h_step_hyp_47648).2.2 w hw).2
      obtain ⟨σ, h_step_hyp_40506, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hp
      have hd : IsAnalyticLtPred γ (σ p.1).1 := by
        rw [hσ]; exact U.schemes_curves_eq_lem_3268 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => IsAbsEqPred26 γ (σ w)) p.1 :=
        ((complex_analytic_prop_of_det_lem_2 matrix_eq_zero_lem_168 hd).comp h_step_hyp_40506).continuousAt
      have h_step_hyp_47996 : ∀ᶠ w in 𝓝 p.1, IsAbsEqPred26 γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (h_eq_hyp_8352.mem_nhds (by simpa [hσ] using hmem))
      have h_step_hyp_38134 : ∀ᶠ w in 𝓝 p.1, CoreArithmeticOneNs U Q w (b.1 w) := by
        filter_upwards [h_step_hyp_47996, matrix_linear_eq_of_mvpoly_poly_lem_12, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := complex_analytic_prop_lem_122 hγ hws
        rwa [← h_eq_hyp_9044 w hw _ hwb hsa]
      have h_eq_hyp_7424 := complex_analytic_mem_of_mvpoly_poly_lem_8 (hb b h_step_hyp_47648).1 (fun w hw => ((hb b h_step_hyp_47648).2.2 w hw).1) hball hp1 h_step_hyp_38134
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨h_step_hyp_47648, h_eq_hyp_7424⟩, rfl⟩, ?_⟩
      rw [← h_eq_hyp_9044 p.1 hp1 _ hmem (complex_analytic_prop_lem_122 hγ hs), complex_analytic_eq_of_det_lem_14 matrix_eq_zero_lem_168 (U.schemes_curves_eq_lem_3268 γ hγ _ hs.2.1)]
  · have hs := complex_analytic_prop_lem_110 hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, h_step_hyp_47648, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (IsAbsEqPred26 γ) p.2 :=
      (complex_analytic_prop_of_det_lem_2 matrix_eq_zero_lem_168 (U.schemes_curves_eq_lem_3268 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (IsAbsEqPred26 γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b h_step_hyp_47648).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, h_eq_hyp_2706⟩ hww
    simp only at hww
    subst hww
    have hs1 := complex_analytic_prop_lem_110 hq
    have det_eq_lem_132 := complex_analytic_prop_lem_110 hq'
    have e1 := ((hb b h_step_hyp_47648).2.2 w hw).2 _ hqb (complex_analytic_prop_lem_122 hγ hs1)
    have e2 := ((hb b h_step_hyp_47648).2.2 w hw).2 _ h_eq_hyp_2706 (complex_analytic_prop_lem_122 hγ det_eq_lem_132)
    have h_step_hyp_62604 : q = q' :=
      calc q = IsAbsEqPred26 γ⁻¹ (IsAbsEqPred26 γ q) := (complex_analytic_eq_of_det_lem_14 matrix_eq_zero_lem_168 (U.schemes_curves_eq_lem_3268 γ hγ _ hs1.2.1)).symm
        _ = IsAbsEqPred26 γ⁻¹ (IsAbsEqPred26 γ q') := by rw [e1, e2]
        _ = q' := complex_analytic_eq_of_det_lem_14 matrix_eq_zero_lem_168 (U.schemes_curves_eq_lem_3268 γ hγ _ det_eq_lem_132.2.1)
    rw [h_step_hyp_62604]

end PureShimura.ComplexAnalyticNs6
