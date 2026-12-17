import Proofs.MvPolynomial.MvpolyMatrixDetDefs3

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

section
variable {g : AuxStruct92} {d e : Type}

private def auxDef_5364 (γ : aux_sym_5458 g) (x : aux_sym_953 g d e) : aux_sym_953 g d e := (x.1, aux_sym_5466 γ x.2)

private lemma aux_eq_lem_7266 (aux_sym_5952 : complexAnalyticDef_5) (x : aux_sym_953 g d e) : auxDef_5364 1 x = x := by
  simp only [auxDef_5364, aux_sym_5466, (aux_sym_5952 g x.2.1).1]

private lemma aux_eq_lem_14850 (aux_sym_5952 : complexAnalyticDef_5) (γ' γ : aux_sym_5458 g) (x : aux_sym_953 g d e)
    (hx : aux_decl_7 γ x.2.1) : auxDef_5364 (γ' * γ) x = auxDef_5364 γ' (auxDef_5364 γ x) := by
  simp only [auxDef_5364, aux_sym_5466, ((aux_sym_5952 g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)}

private lemma continuous_lem_91 (aux_sym_5952 : complexAnalyticDef_5) (hS : MvpolySubgroupComplexStruct6 h S Γ) {γ : aux_sym_5458 g} (hγ : γ ∈ Γ) :
    ContinuousOn (auxDef_5364 γ) S := by
  intro x hx
  have ha : ContinuousAt (auxDef_2809 γ) x.2.1 :=
    ((aux_sym_5952 g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : aux_sym_953 g d e => (y.1, (auxDef_2809 γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : aux_sym_953 g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma aux_mem_lem_1084 (aux_sym_5952 : complexAnalyticDef_5) (hS : MvpolySubgroupComplexStruct6 h S Γ) {p : aux_sym_953 g d e} {γ : aux_sym_5458 g}
    (hγ : γ ∈ Γ) {x : aux_sym_953 g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : auxDef_5364 γ x ∈ connectedComponentIn S p) {y : aux_sym_953 g d e}
    (hy : y ∈ connectedComponentIn S p) : auxDef_5364 γ y ∈ connectedComponentIn S p := by
  have hsub : auxDef_5364 γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.aux_sym_940 γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (auxDef_5364 γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((continuous_lem_91 aux_sym_5952 hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def aux_sym_472 (aux_sym_5952 : complexAnalyticDef_5) (hS : MvpolySubgroupComplexStruct6 h S Γ) (p : aux_sym_953 g d e) (hp : p ∈ S) : Subgroup (aux_sym_5458 g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, auxDef_5364 γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [aux_eq_lem_7266 aux_sym_5952]⟩
  mul_mem' := by
    intro a b h_step_36365 h_step_33701
    obtain ⟨ha, h_step_43722⟩ := h_step_36365
    obtain ⟨hb, h_step_8670⟩ := h_step_33701
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [aux_eq_lem_14850 aux_sym_5952 a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact h_step_43722 _ (h_step_8670 y hy)
  inv_mem' := by
    intro a h_step_36365
    obtain ⟨ha, h_step_43722⟩ := h_step_36365
    have h_step_20161 := mem_connectedComponentIn hp
    have h_step_14939 : auxDef_5364 a⁻¹ (auxDef_5364 a p) = p := by
      rw [← aux_eq_lem_14850 aux_sym_5952 a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, aux_eq_lem_7266 aux_sym_5952]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact aux_mem_lem_1084 aux_sym_5952 hS (Γ.inv_mem ha) (h_step_43722 p h_step_20161) (by rw [h_step_14939]; exact h_step_20161) hy

private lemma complex_lem_59 (aux_sym_5952 : complexAnalyticDef_5) (hS : MvpolySubgroupComplexStruct6 h S Γ) {γ : aux_sym_5458 g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → AuxNs473 g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (h_step_23319 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => aux_sym_5466 γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (auxDef_2809 γ) (σ w).1 := ((aux_sym_5952 g (σ w).1).2 γ ((hS.mem _ (h_step_23319 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (auxDef_2809 γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : AuxNs473 g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : AuxNs473 g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := auxDef_2809 γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma dist_mem_of_complex_lem_6 (aux_sym_5952 : complexAnalyticDef_5) (hS : MvpolySubgroupComplexStruct6 h S Γ) {p : aux_sym_953 g d e} {γ : aux_sym_5458 g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → AuxNs473 g e} {aux_sym_6643 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball aux_sym_6643 r)) (h_step_23319 : ∀ w ∈ ball aux_sym_6643 r, (w, σ w) ∈ S)
    {aux_sym_3055 : d → ℂ} (hw1 : aux_sym_3055 ∈ ball aux_sym_6643 r) (h1 : (aux_sym_3055, aux_sym_5466 γ (σ aux_sym_3055)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball aux_sym_6643 r, (w, aux_sym_5466 γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => auxDef_5364 γ (w, σ w)) (ball aux_sym_6643 r) :=
    (continuous_lem_91 aux_sym_5952 hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) h_step_23319
  have hsub : (fun w => auxDef_5364 γ (w, σ w)) '' ball aux_sym_6643 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.aux_sym_940 γ hγ _ (h_step_23319 w hw)
  have := ((convex_ball aux_sym_6643 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h_step_48525 : auxDef_5364 γ (aux_sym_3055, σ aux_sym_3055) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h_step_48525] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem aux_lem_30511 : aux_decl_742 := by
  intro aux_sym_5952 g d e _ _ h S Γ hS p hp
  classical
  refine ⟨aux_sym_472 aux_sym_5952 hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro aux_sym_6643 hw0
    obtain ⟨r, hr, 𝓑, hfin, h_step_6366, hcov⟩ := hS.loc aux_sym_6643 hw0
    let good : ((d → ℂ) → AuxNs473 g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball aux_sym_6643 r, (w, aux_sym_5466 γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → AuxNs473 g e) → aux_sym_5458 g := fun σ => if hg : good σ then hg.choose else 1
    have h_step_46044 : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball aux_sym_6643 r, (w, aux_sym_5466 (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => aux_sym_5466 (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨h_step_17586, hg⟩, rfl⟩
      obtain ⟨hγ, aux_sym_3055, hw1, h1⟩ := h_step_46044 σ hg
      exact ⟨complex_lem_59 aux_sym_5952 hS hγ (h_step_6366 σ h_step_17586).1 (h_step_6366 σ h_step_17586).2,
        dist_mem_of_complex_lem_6 aux_sym_5952 hS hγ (h_step_6366 σ h_step_17586).1 (h_step_6366 σ h_step_17586).2 hw1 h1⟩
    · intro q hq aux_sym_1386
      obtain ⟨γ, hγ, σ, h_step_17586, h_step_32000⟩ := hcov q (hCS hq) aux_sym_1386
      have hg : good σ := ⟨γ, hγ, q.1, aux_sym_1386, by rw [← h_step_32000]; exact hq⟩
      obtain ⟨h_step_33313, aux_sym_3055, hw1, h1⟩ := h_step_46044 σ hg
      have h_step_2856 := dist_mem_of_complex_lem_6 aux_sym_5952 hS h_step_33313 (h_step_6366 σ h_step_17586).1 (h_step_6366 σ h_step_17586).2 hw1 h1
      have hden : aux_decl_7 (pick σ) (σ q.1).1 :=
        (hS.mem _ ((h_step_6366 σ h_step_17586).2 q.1 aux_sym_1386)).2 _ h_step_33313
      have aux_sym_4717 : auxDef_5364 (γ * (pick σ)⁻¹) (q.1, aux_sym_5466 (pick σ) (σ q.1)) = q := by
        have := aux_eq_lem_14850 aux_sym_5952 (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show auxDef_5364 _ (auxDef_5364 (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl h_step_32000.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h_step_33313)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => aux_mem_lem_1084 aux_sym_5952 hS hδ (h_step_2856 q.1 aux_sym_1386)
        (by rw [aux_sym_4717]; exact hq) hy⟩, _, ⟨σ, ⟨h_step_17586, hg⟩, rfl⟩, (congrArg Prod.snd aux_sym_4717).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end aux_sym_6671.aux_sym_298
