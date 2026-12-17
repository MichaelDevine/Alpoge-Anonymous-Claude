import Proofs.MvPolynomial.MvpolyMatrixDetDefs3
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

section
variable {g : AuxStruct92} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma complex_analytic_of_mvpoly_lem_13 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => aux_sym_7206 P (f x) (k x)) z := by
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
  have hsum : (fun x => aux_sym_7206 P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [aux_sym_7206, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma complex_analytic_lem_132 (aux_sym_5952 : complexAnalyticDef_5) {γ : aux_sym_5458 g} {q : AuxNs473 g e}
    (hd : aux_decl_7 γ q.1) : AnalyticAt ℂ (aux_sym_5466 (e := e) γ) q :=
  (((aux_sym_5952 g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma aux_eq_lem_16025 (aux_sym_5952 : complexAnalyticDef_5) {γ : aux_sym_5458 g} {q : AuxNs473 g e}
    (hd : aux_decl_7 γ q.1) : aux_sym_5466 γ⁻¹ (aux_sym_5466 γ q) = q := by
  have h := (((aux_sym_5952 g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (aux_sym_5952 g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma aux_lem_28770 {U : AuxNs2909 g m} {Q : AuxNs2290 d (m ⊕ e)} {p : aux_sym_953 g d e}
    (hp : p ∈ aux_sym_4316 U Q) : aux_sym_9970 U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, aux_sym_398⟩ := hp
  simpa [hσ] using aux_sym_398.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma of_complex_lem_900 {U : AuxNs2909 g m} {Q : AuxNs2290 d (m ⊕ e)} {w : d → ℂ} {q : AuxNs473 g e} {γ : aux_sym_5458 g}
    (hγ : γ ∈ U.Γ) (hs : aux_sym_9970 U Q w q) : aux_sym_9970 U Q w (aux_sym_5466 γ q) := by
  obtain ⟨hh, h_step_54887, hP⟩ := hs
  obtain ⟨h_step_27742, hx⟩ := U.aux_sym_940 γ hγ q.1 h_step_54887
  exact ⟨hh, h_step_27742, fun j => by simpa [aux_sym_5466, hx] using hP j⟩

private lemma dist_mem_of_mvpoly_complex_lem {U : AuxNs2909 g m} {Q : AuxNs2290 d (m ⊕ e)} {aux_sym_6643 aux_sym_3055 : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → AuxNs473 g e} (hσ : AnalyticOnNhd ℂ σ (ball aux_sym_6643 r))
    (h_step_54887 : ∀ w ∈ ball aux_sym_6643 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball aux_sym_6643 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : aux_sym_3055 ∈ ball aux_sym_6643 r) (aux_sym_398 : ∀ᶠ w in 𝓝 aux_sym_3055, aux_sym_9970 U Q w (σ w)) :
    ∀ w ∈ ball aux_sym_6643 r, aux_sym_9970 U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, h_step_54887 w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => aux_sym_7206 (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball aux_sym_6643 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.aux_sym_5420 _ (h_step_54887 w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine complex_analytic_of_mvpoly_lem_13 (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have aux_sym_6647 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball aux_sym_6643 r).isPreconnected
    hw1 (aux_sym_398.mono fun w hw => hw.2.2 j)
  simpa using aux_sym_6647 hw

end

theorem aux_lem_17509 : auxDef_442 := by
  intro aux_sym_5952 _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun aux_sym_6643 hw0 => ?_, fun p hp => ?_⟩
  · have hs := aux_lem_28770 hp
    exact ⟨hs.1, fun γ hγ => U.aux_sym_8917 γ hγ _ hs.2.1⟩
  · have hs := aux_lem_28770 hp
    obtain ⟨σ, h_step_35766, hσ, aux_sym_398⟩ := hp
    have hd : aux_decl_7 γ (σ p.1).1 := by
      rw [hσ]; exact U.aux_sym_8917 γ hγ _ hs.2.1
    exact ⟨fun w => aux_sym_5466 γ (σ w), (complex_analytic_lem_132 aux_sym_5952 hd).comp h_step_35766, by simp [hσ],
      aux_sym_398.mono fun w hw => of_complex_lem_900 hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q aux_sym_6643 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball aux_sym_6643 r, aux_sym_9970 U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨h_step_42138, h_step_2799⟩, rfl⟩
      refine ⟨(hb b h_step_42138).1, fun w hw => ⟨b.1, (hb b h_step_42138).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using h_step_2799 w' hw'
    · intro p hp hp1
      have hs := aux_lem_28770 hp
      obtain ⟨γ, hγ, b, h_step_42138, hmem⟩ := hcov p.1 hp1 p.2 hs
      have h_step_47931 := (hb b h_step_42138).2.1
      have h_step_51738 := fun w hw => ((hb b h_step_42138).2.2 w hw).2
      obtain ⟨σ, h_step_35766, hσ, aux_sym_398⟩ := hp
      have hd : aux_decl_7 γ (σ p.1).1 := by
        rw [hσ]; exact U.aux_sym_8917 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => aux_sym_5466 γ (σ w)) p.1 :=
        ((complex_analytic_lem_132 aux_sym_5952 hd).comp h_step_35766).continuousAt
      have h_step_42453 : ∀ᶠ w in 𝓝 p.1, aux_sym_5466 γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (h_step_47931.mem_nhds (by simpa [hσ] using hmem))
      have h_step_33668 : ∀ᶠ w in 𝓝 p.1, aux_sym_9970 U Q w (b.1 w) := by
        filter_upwards [h_step_42453, aux_sym_398, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := of_complex_lem_900 hγ hws
        rwa [← h_step_51738 w hw _ hwb hsa]
      have h_step_42545 := dist_mem_of_mvpoly_complex_lem (hb b h_step_42138).1 (fun w hw => ((hb b h_step_42138).2.2 w hw).1) hball hp1 h_step_33668
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨h_step_42138, h_step_42545⟩, rfl⟩, ?_⟩
      rw [← h_step_51738 p.1 hp1 _ hmem (of_complex_lem_900 hγ hs), aux_eq_lem_16025 aux_sym_5952 (U.aux_sym_8917 γ hγ _ hs.2.1)]
  · have hs := aux_lem_28770 hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, h_step_42138, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (aux_sym_5466 γ) p.2 :=
      (complex_analytic_lem_132 aux_sym_5952 (U.aux_sym_8917 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (aux_sym_5466 γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b h_step_42138).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, h_step_15593⟩ hww
    simp only at hww
    subst hww
    have hs1 := aux_lem_28770 hq
    have aux_sym_4074 := aux_lem_28770 hq'
    have e1 := ((hb b h_step_42138).2.2 w hw).2 _ hqb (of_complex_lem_900 hγ hs1)
    have e2 := ((hb b h_step_42138).2.2 w hw).2 _ h_step_15593 (of_complex_lem_900 hγ aux_sym_4074)
    have h_step_55426 : q = q' :=
      calc q = aux_sym_5466 γ⁻¹ (aux_sym_5466 γ q) := (aux_eq_lem_16025 aux_sym_5952 (U.aux_sym_8917 γ hγ _ hs1.2.1)).symm
        _ = aux_sym_5466 γ⁻¹ (aux_sym_5466 γ q') := by rw [e1, e2]
        _ = q' := aux_eq_lem_16025 aux_sym_5952 (U.aux_sym_8917 γ hγ _ aux_sym_4074.2.1)
    rw [h_step_55426]

end aux_sym_6671.aux_sym_298
