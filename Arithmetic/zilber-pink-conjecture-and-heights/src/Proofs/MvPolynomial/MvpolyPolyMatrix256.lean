import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

private lemma complex_continuous_of_mvpoly_lem_5 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => aux_sym_7206 P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => aux_sym_7206 P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold aux_sym_7206
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuous_lem_90 {g : AuxStruct92} {m e : Type} [Fintype m] [Fintype e] (U : AuxNs2909 g m)
    {q : AuxNs473 g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : AuxNs473 g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.aux_sym_5420 _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma complex_nhds_eq_lem_2 {g : AuxStruct92} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : auxDef_13623) (U : AuxNs2909 g m) (Q : AuxNs2290 d (m ⊕ e)) (aux_sym_6643 : d → ℂ)
    (hw0 : MvPolynomial.eval aux_sym_6643 Q.h ≠ 0) (q : AuxNs473 g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 aux_sym_6643, ∃ O : Set (AuxNs473 g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → AuxNs473 g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, aux_sym_9970 U Q w q' → q' = σ w := by
  by_cases hs : aux_sym_9970 U Q aux_sym_6643 q
  · obtain ⟨σ, hσ, h_step_41279, hloc⟩ := hA g m d e U Q aux_sym_6643 q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, h_step_54392⟩ := _root_.eventually_nhds_iff.1 hpb
    have h_step_54887 : ∀ᶠ w in 𝓝 aux_sym_6643, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) aux_sym_6643 := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [h_step_41279]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and h_step_54887),
      O, hOo, h_step_54392, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' h_step_2799 => hp hw.1 (hO q' hq') h_step_2799⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, aux_sym_7206 (Q.P j) aux_sym_6643 (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have aux_sym_8282 : ContinuousAt (fun p : (d → ℂ) × AuxNs473 g e => Sum.elim (U.x p.2.1) p.2.2 j) (aux_sym_6643, q) :=
      ContinuousAt.comp (g := fun q' : AuxNs473 g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (continuous_lem_90 U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × AuxNs473 g e => aux_sym_7206 (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (aux_sym_6643, q) :=
      (complex_continuous_of_mvpoly_lem_5 (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × AuxNs473 g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk aux_sym_8282)
    have aux_sym_8036 := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at aux_sym_8036
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := aux_sym_8036
    obtain ⟨O, hO, hOo, h_step_54392⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, h_step_54392, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' h_step_2799 => (hp hw (hO q' hq') (h_step_2799.2.2 j)).elim⟩⟩

theorem aux_lem_22425 : auxDef_527 := by
  intro hA hB g m d e _ _ _ U Q aux_sym_6643 hw0
  obtain ⟨K, hK, h_step_5514, aux_sym_398⟩ := hB g m d e U Q aux_sym_6643 hw0
  choose N hN O hO h_step_54392 σ hσ h_step_19365 using
    fun q : K => complex_nhds_eq_lem_2 hA U Q aux_sym_6643 hw0 q.1 (h_step_5514 q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, h_step_54392 ⟨q, hq⟩⟩)
  have aux_sym_3246 : ∀ᶠ w in 𝓝 aux_sym_6643, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, aux_sym_9970 U Q w q → ∃ γ ∈ U.Γ, aux_sym_5466 γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (aux_sym_398.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_3246
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball aux_sym_6643 r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => h_step_19365 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, h_step_1670⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, h_step_9622⟩ := Set.mem_iUnion₂.1 (ht h_step_1670)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, h_step_9622⟩

end aux_sym_6671.aux_sym_298
