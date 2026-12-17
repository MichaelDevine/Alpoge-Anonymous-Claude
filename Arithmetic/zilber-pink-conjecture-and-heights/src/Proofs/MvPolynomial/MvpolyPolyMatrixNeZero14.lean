import Proofs.MvPolynomial.MvpolyMatrixDetDefs3
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

private lemma poly_ne_zero_of_mvpoly_complex_lem {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : aux_sym_7206 P w y = 0) :
    aux_sym_7206 (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => aux_sym_7206 R w y) huv
  simp only [aux_sym_7206, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem aux_lem_33077 : auxDef_3502 := by
  intro aux_sym_9176 aux_sym_10307 g m d e _ _ _ U Q aux_sym_6643 q0 h_step_2799
  classical
  obtain ⟨hh, h_step_54887, aux_sym_5102⟩ := h_step_2799
  have aux_sym_2511 : ∀ j, aux_sym_7206 (Polynomial.derivative (Q.P j)) aux_sym_6643 (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => poly_ne_zero_of_mvpoly_complex_lem _ _ (Q.sep j) aux_sym_6643 _ hh (aux_sym_5102 j)
  choose y h_step_47256 h_step_20220 _ h_step_9041 using fun j => aux_sym_9176 d (Q.P j) aux_sym_6643 _ (aux_sym_5102 j) (aux_sym_2511 j)
  obtain ⟨f, hf⟩ := U.aux_sym_8220 q0.1 h_step_54887
  have h_step_39579 : AnalyticAt ℂ U.x q0.1 := U.aux_sym_5420 q0.1 h_step_54887
  have h_step_45542 : AnalyticAt ℂ (fun v (p : aux_sym_6959 g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp h_step_39579 (f p)
  obtain ⟨ψ, h_step_7609, hψφ, -⟩ := aux_sym_10307 (aux_sym_6959 g) (fun v p => U.x v (f p)) q0.1 h_step_45542 hf
  have aux_sym_7472 : (fun w (p : aux_sym_6959 g) => y (Sum.inl (f p)) w) aux_sym_6643 = fun p => U.x q0.1 (f p) := by
    funext p
    exact h_step_20220 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (h_step_7609.comp_of_eq (analyticAt_pi_iff.mpr fun p => h_step_47256 _) aux_sym_7472) ?_
    exact analyticAt_pi_iff.mpr fun k => h_step_47256 _
  · refine Prod.ext ?_ (funext fun k => h_step_20220 (Sum.inr k))
    show ψ ((fun w (p : aux_sym_6959 g) => y (Sum.inl (f p)) w) aux_sym_6643) = q0.1
    rw [aux_sym_7472]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × AuxNs473 g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (aux_sym_6643, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp h_step_39579 i).continuousAt).comp (x := (aux_sym_6643, q0))
          (f := fun p : (d → ℂ) × AuxNs473 g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (h_step_9041 j)
    have h_step_14939 := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (aux_sym_6643, q0)) hψφ
    filter_upwards [hroots, h_step_14939] with p hp h_step_33 hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := h_step_33.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end aux_sym_6671.aux_sym_298
