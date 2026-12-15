import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open Filter Topology Metric

private lemma complex_analytic_prop_lem_122 {g : CoreArithmeticNs1034} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : MatrixLinearNs1134 g m}
    {Q : ComplexAnalyticNs60 d (m ⊕ e)} {w : d → ℂ} {q : TensorLiouvilleUltraNs g e} {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ U.Γ)
    (hq : CoreArithmeticOneNs U Q w q) : CoreArithmeticOneNs U Q w (IsAbsEqPred26 γ q) := by
  obtain ⟨hh, h_step_hyp_61992, heq⟩ := hq
  refine ⟨hh, (U.schemes_curves_eq_lem_248 γ hγ q.1 h_step_hyp_61992).1, ?_⟩
  simpa only [IsAbsEqPred26, (U.schemes_curves_eq_lem_248 γ hγ q.1 h_step_hyp_61992).2] using heq

theorem core_arithmetic_eq_lem_25352 : IsComplexAnalyticEqPred80 := by
  intro val_fld_4472 val_fld_1340 g m d _ _ U Q Z i IsConvexMeasureExistsPred82 h_step_hyp_59316 h_step_hyp_1654 hsurj
  obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ := (val_fld_4472 d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, h_step_hyp_59916, hball, h_finite_hyp_156, hcov⟩ := val_fld_1340 g m d Empty U Q polynomial_rings_lt_lem_158 hw0
  have norm_le_lem_480 : ball polynomial_rings_lt_lem_158 (r / 2) ⊆ ball polynomial_rings_lt_lem_158 r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall polynomial_rings_lt_lem_158 (r / 2) ⊆ ball polynomial_rings_lt_lem_158 r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (IsConvexMeasureExistsPred82.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall polynomial_rings_lt_lem_158 (r / 2)) := by
    intro b
    have hb := h_finite_hyp_156 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball polynomial_rings_lt_lem_158 r) :=
      U.matrix_linear_eq_lem_6810.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall polynomial_rings_lt_lem_158 (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have h_mem_hyp_1906 : ∀ w ∈ ball polynomial_rings_lt_lem_158 (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (norm_le_lem_480 hw))
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_30824⟩ := h_step_hyp_59316 hz
    let q : TensorLiouvilleUltraNs g Empty := (v, fun e => e.elim)
    have hq : CoreArithmeticOneNs U Q w q := by
      refine ⟨hball w (norm_le_lem_480 hw), core_arithmetic_eq_lem_15176, fun j => ?_⟩
      rcases j with j | e
      · have := h_step_hyp_1654 z hz j
        rw [hzw, ← h_step_hyp_30824] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (norm_le_lem_480 hw) q hq
    have heq := ((h_finite_hyp_156 b hb).2.2 w (norm_le_lem_480 hw)).2 _ hmem (complex_analytic_prop_lem_122 hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).2).trans h_step_hyp_30824
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨matrix_linear_eq_lem_4104, -⟩ := h_mem_hyp_1906 polynomial_rings_lt_lem_158 (mem_ball_self (half_pos hr))
  have := h_step_hyp_59916.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball polynomial_rings_lt_lem_158 (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball polynomial_rings_lt_lem_158 (r / 2)
    · obtain ⟨b, hb⟩ := h_mem_hyp_1906 w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨matrix_linear_eq_lem_4104, Or.inr hw⟩
  obtain ⟨p, h_step_hyp_24618, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball polynomial_rings_lt_lem_158 (r / 2)) isOpen_ball ⟨polynomial_rings_lt_lem_158, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball polynomial_rings_lt_lem_158 (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, h_step_hyp_24618⟩
  refine ⟨p, b.1.1, (h_finite_hyp_156 b.1 b.2).1 p (norm_le_lem_480 h_step_hyp_24618), Filter.mem_of_superset hV fun w hw => ?_⟩
  have h_step_hyp_3576 : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨h_eq_hyp_1896, h_step_hyp_7348⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := h_step_hyp_3576.2
  have hwr : w ∈ ball polynomial_rings_lt_lem_158 r := hcb h_step_hyp_3576.1
  refine ⟨⟨hball w hwr, ((h_finite_hyp_156 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, h_eq_hyp_1896, h_step_hyp_7348⟩
  rcases j with j | e
  · have := h_step_hyp_1654 _ h_eq_hyp_1896 j
    rw [h_step_hyp_7348] at this
    exact this
  · exact e.elim

end PureShimura.ComplexAnalyticNs6
