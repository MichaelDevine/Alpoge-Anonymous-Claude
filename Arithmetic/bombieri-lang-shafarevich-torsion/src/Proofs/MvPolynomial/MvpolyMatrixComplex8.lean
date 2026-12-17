import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

theorem aux_lem_4775 : mvpolySubgroupComplexDef_3 := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨aux_sym_6643, hw0⟩ : ∃ aux_sym_6643 : d → ℂ, MvPolynomial.eval aux_sym_6643 h ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    exact hS.ne (MvPolynomial.funext fun x => by simp [aux_sym_3246 x])
  obtain ⟨r, hr, 𝓑, hfin, h_step_6366, hcover⟩ := hS.loc aux_sym_6643 hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, h_step_21131⟩ := Metric.isOpen_iff.1 hopen aux_sym_6643 hw0
  set B : Set (d → ℂ) := ball aux_sym_6643 (min r ε)
  have h_step_46061 : B ⊆ ball aux_sym_6643 r := ball_subset_ball (min_le_left _ _)
  have h_step_4549 : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    h_step_21131 (ball_subset_ball (min_le_right _ _) hw)
  have h_step_1106 : IsOpen B := isOpen_ball
  have h_step_3820 : B.Nonempty := ⟨aux_sym_6643, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (h_step_6366 σ hσ).2 w (h_step_46061 hw)
    obtain ⟨h_step_23794, h_step_21332⟩ := X.aux_sym_5420 _ hp
    have h_step_34771 : ContinuousAt σ w := ((h_step_6366 σ hσ).1 w (h_step_46061 hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp h_step_34771
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) h_step_23794.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ aux_sym_7103 g' := by
      filter_upwards [h_step_1106.mem_nhds hw] with y hy
      exact (X.aux_sym_5420 _ ((h_step_6366 σ hσ).2 y (h_step_46061 hy))).2
    exact (hφ _ h_step_21332).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → AuxNs473 g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have h_step_15113 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (h_step_4549 w hw)
    obtain ⟨γ, hγ, σ, hσ, h_step_29398⟩ := hcover (w, q) hq (h_step_46061 hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (h_step_6366 σ hσ).2 w (h_step_46061 hw)
    have h_step_36421 : X.pr (auxDef_2809 γ (σ w).1) = auxDef_2809 (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.aux_sym_2144 ⟨γ, hγ⟩ (w, σ w) hp
    have aux_sym_1386 : q.1 = auxDef_2809 γ (σ w).1 := by
      change q = aux_sym_5466 γ (σ w) at h_step_29398
      rw [h_step_29398]
      rfl
    rw [aux_sym_1386, h_step_36421, hinv _ _ (X.aux_sym_5420 _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact h_step_1106.isClosed_compl
    · exact isClosed_closure
  have h_step_54226 : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, h_step_3140⟩ := h_step_15113 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure h_step_3140⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc h_step_54226).inter_open_nonempty B h_step_1106 h_step_3820
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (h_step_6366 σ hσ).1 x (h_step_46061 hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter h_step_1106).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(h_step_6366 σ hσ).2 w (h_step_46061 hw.2), ?_⟩
    have aux_sym_446 := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have h_step_5657 : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono h_step_5657 aux_sym_446

end aux_sym_9078.aux_sym_5475
