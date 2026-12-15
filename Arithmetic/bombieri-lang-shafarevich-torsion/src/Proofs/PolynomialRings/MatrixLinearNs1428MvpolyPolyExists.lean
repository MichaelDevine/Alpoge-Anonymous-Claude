import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

theorem mvpoly_poly_exists_lem_30 : IsMvpolyPolyContEventuallyPred := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ : ∃ polynomial_rings_lt_lem_158 : d → ℂ, MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact hS.ne (MvPolynomial.funext fun x => by simp [core_arithmetic_eq_lem_7230 x])
  obtain ⟨r, hr, 𝓑, hfin, h_step_hyp_7254, hcover⟩ := hS.loc polynomial_rings_lt_lem_158 hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, h_step_hyp_23848⟩ := Metric.isOpen_iff.1 hopen polynomial_rings_lt_lem_158 hw0
  set B : Set (d → ℂ) := ball polynomial_rings_lt_lem_158 (min r ε)
  have h_subset_hyp_210 : B ⊆ ball polynomial_rings_lt_lem_158 r := ball_subset_ball (min_le_left _ _)
  have h_mvpoly_poly_ne_zero_hyp : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    h_step_hyp_23848 (ball_subset_ball (min_le_right _ _) hw)
  have h_step_hyp_1302 : IsOpen B := isOpen_ball
  have h_exists_hyp_30 : B.Nonempty := ⟨polynomial_rings_lt_lem_158, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (h_step_hyp_7254 σ hσ).2 w (h_subset_hyp_210 hw)
    obtain ⟨h_step_hyp_26908, h_step_hyp_24068⟩ := X.matrix_linear_eq_lem_6810 _ hp
    have h_cont_hyp_160 : ContinuousAt σ w := ((h_step_hyp_7254 σ hσ).1 w (h_subset_hyp_210 hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp h_cont_hyp_160
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) h_step_hyp_26908.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ ArtinGaloisNs2080 g' := by
      filter_upwards [h_step_hyp_1302.mem_nhds hw] with y hy
      exact (X.matrix_linear_eq_lem_6810 _ ((h_step_hyp_7254 σ hσ).2 y (h_subset_hyp_210 hy))).2
    exact (hφ _ h_step_hyp_24068).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → TensorLiouvilleUltraNs g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have h_exists_hyp_136 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (h_mvpoly_poly_ne_zero_hyp w hw)
    obtain ⟨γ, hγ, σ, hσ, h_step_hyp_33384⟩ := hcover (w, q) hq (h_subset_hyp_210 hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (h_step_hyp_7254 σ hσ).2 w (h_subset_hyp_210 hw)
    have h_step_hyp_41256 : X.pr (complexAnalyticDef_36 γ (σ w).1) = complexAnalyticDef_36 (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.zmod_eq_lem_226 ⟨γ, hγ⟩ (w, σ w) hp
    have polynomial_rings_eq_lem_774 : q.1 = complexAnalyticDef_36 γ (σ w).1 := by
      change q = IsAbsEqPred26 γ (σ w) at h_step_hyp_33384
      rw [h_step_hyp_33384]
      rfl
    rw [polynomial_rings_eq_lem_774, h_step_hyp_41256, hinv _ _ (X.matrix_linear_eq_lem_6810 _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact h_step_hyp_1302.isClosed_compl
    · exact isClosed_closure
  have h_step_hyp_61286 : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, h_step_hyp_3576⟩ := h_exists_hyp_136 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure h_step_hyp_3576⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc h_step_hyp_61286).inter_open_nonempty B h_step_hyp_1302 h_exists_hyp_30
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (h_step_hyp_7254 σ hσ).1 x (h_subset_hyp_210 hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter h_step_hyp_1302).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(h_step_hyp_7254 σ hσ).2 w (h_subset_hyp_210 hw.2), ?_⟩
    have polynomial_rings_eq_lem_148 := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have h_step_hyp_6472 : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono h_step_hyp_6472 polynomial_rings_eq_lem_148

end MatrixLinearNs2372.MatrixLinearNs1428
