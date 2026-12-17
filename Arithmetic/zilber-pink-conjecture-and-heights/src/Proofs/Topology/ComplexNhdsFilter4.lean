import Proofs.MvPolynomial.MvpolyMatrixDetDefs3
set_option autoImplicit false

namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open Filter Topology Metric

private lemma of_complex_lem_900 {g : AuxStruct92} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : AuxNs2909 g m}
    {Q : AuxNs2290 d (m ⊕ e)} {w : d → ℂ} {q : AuxNs473 g e} {γ : aux_sym_5458 g} (hγ : γ ∈ U.Γ)
    (hq : aux_sym_9970 U Q w q) : aux_sym_9970 U Q w (aux_sym_5466 γ q) := by
  obtain ⟨hh, h_step_54887, heq⟩ := hq
  refine ⟨hh, (U.aux_sym_940 γ hγ q.1 h_step_54887).1, ?_⟩
  simpa only [aux_sym_5466, (U.aux_sym_940 γ hγ q.1 h_step_54887).2] using heq

theorem aux_lem_32883 : auxDef_2884 := by
  intro aux_sym_7365 aux_sym_2445 g m d _ _ U Q Z i aux_sym_5944 h_step_52480 h_step_1431 hsurj
  obtain ⟨aux_sym_6643, hw0⟩ := (aux_sym_7365 d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, h_step_53028, hball, h_step_37615, hcov⟩ := aux_sym_2445 g m d Empty U Q aux_sym_6643 hw0
  have aux_sym_4352 : ball aux_sym_6643 (r / 2) ⊆ ball aux_sym_6643 r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall aux_sym_6643 (r / 2) ⊆ ball aux_sym_6643 r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (aux_sym_5944.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall aux_sym_6643 (r / 2)) := by
    intro b
    have hb := h_step_37615 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball aux_sym_6643 r) :=
      U.aux_sym_5420.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall aux_sym_6643 (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have h_step_24074 : ∀ w ∈ ball aux_sym_6643 (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (aux_sym_4352 hw))
    obtain ⟨v, aux_sym_6589, h_step_27208⟩ := h_step_52480 hz
    let q : AuxNs473 g Empty := (v, fun e => e.elim)
    have hq : aux_sym_9970 U Q w q := by
      refine ⟨hball w (aux_sym_4352 hw), aux_sym_6589, fun j => ?_⟩
      rcases j with j | e
      · have := h_step_1431 z hz j
        rw [hzw, ← h_step_27208] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (aux_sym_4352 hw) q hq
    have heq := ((h_step_37615 b hb).2.2 w (aux_sym_4352 hw)).2 _ hmem (of_complex_lem_900 hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.aux_sym_940 γ hγ v aux_sym_6589).2).trans h_step_27208
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨aux_sym_3389, -⟩ := h_step_24074 aux_sym_6643 (mem_ball_self (half_pos hr))
  have := h_step_53028.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball aux_sym_6643 (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball aux_sym_6643 (r / 2)
    · obtain ⟨b, hb⟩ := h_step_24074 w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨aux_sym_3389, Or.inr hw⟩
  obtain ⟨p, h_step_21788, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball aux_sym_6643 (r / 2)) isOpen_ball ⟨aux_sym_6643, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball aux_sym_6643 (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, h_step_21788⟩
  refine ⟨p, b.1.1, (h_step_37615 b.1 b.2).1 p (aux_sym_4352 h_step_21788), Filter.mem_of_superset hV fun w hw => ?_⟩
  have h_step_3140 : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨h_step_10824, h_step_6445⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := h_step_3140.2
  have hwr : w ∈ ball aux_sym_6643 r := hcb h_step_3140.1
  refine ⟨⟨hball w hwr, ((h_step_37615 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, h_step_10824, h_step_6445⟩
  rcases j with j | e
  · have := h_step_1431 _ h_step_10824 j
    rw [h_step_6445] at this
    exact this
  · exact e.elim

end aux_sym_6671.aux_sym_298
