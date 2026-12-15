import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

section
variable {g : CoreArithmeticNs1034} {d e : Type}

private def complexAnalyticDef_60 (γ : IsMultiplicativeSpectrumPoint g) (x : WittSubspaceNs134 g d e) : WittSubspaceNs134 g d e := (x.1, IsAbsEqPred26 γ x.2)

private lemma det_ne_zero_lem_74 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (x : WittSubspaceNs134 g d e) : complexAnalyticDef_60 1 x = x := by
  simp only [complexAnalyticDef_60, IsAbsEqPred26, (matrix_eq_zero_lem_168 g x.2.1).1]

private lemma complex_analytic_eq_of_det_lem_12 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (γ' γ : IsMultiplicativeSpectrumPoint g) (x : WittSubspaceNs134 g d e)
    (hx : IsAnalyticLtPred γ x.2.1) : complexAnalyticDef_60 (γ' * γ) x = complexAnalyticDef_60 γ' (complexAnalyticDef_60 γ x) := by
  simp only [complexAnalyticDef_60, IsAbsEqPred26, ((matrix_eq_zero_lem_168 g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 g d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}

private lemma cont_prop_lem_34 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (hS : AnalyticMvpolyPolyStruct h S Γ) {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ Γ) :
    ContinuousOn (complexAnalyticDef_60 γ) S := by
  intro x hx
  have ha : ContinuousAt (complexAnalyticDef_36 γ) x.2.1 :=
    ((matrix_eq_zero_lem_168 g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : WittSubspaceNs134 g d e => (y.1, (complexAnalyticDef_36 γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : WittSubspaceNs134 g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma complex_analytic_mem_lem_56 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (hS : AnalyticMvpolyPolyStruct h S Γ) {p : WittSubspaceNs134 g d e} {γ : IsMultiplicativeSpectrumPoint g}
    (hγ : γ ∈ Γ) {x : WittSubspaceNs134 g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : complexAnalyticDef_60 γ x ∈ connectedComponentIn S p) {y : WittSubspaceNs134 g d e}
    (hy : y ∈ connectedComponentIn S p) : complexAnalyticDef_60 γ y ∈ connectedComponentIn S p := by
  have hsub : complexAnalyticDef_60 γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.schemes_curves_eq_lem_248 γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (complexAnalyticDef_60 γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((cont_prop_lem_34 matrix_eq_zero_lem_168 hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def artin_galois_exists_of_submodule_lem (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (hS : AnalyticMvpolyPolyStruct h S Γ) (p : WittSubspaceNs134 g d e) (hp : p ∈ S) : Subgroup (IsMultiplicativeSpectrumPoint g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, complexAnalyticDef_60 γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [det_ne_zero_lem_74 matrix_eq_zero_lem_168]⟩
  mul_mem' := by
    intro a b h_mem_hyp_2806 h_exists_hyp_286
    obtain ⟨ha, h_mem_hyp_3354⟩ := h_mem_hyp_2806
    obtain ⟨hb, h_step_hyp_9860⟩ := h_exists_hyp_286
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [complex_analytic_eq_of_det_lem_12 matrix_eq_zero_lem_168 a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact h_mem_hyp_3354 _ (h_step_hyp_9860 y hy)
  inv_mem' := by
    intro a h_mem_hyp_2806
    obtain ⟨ha, h_mem_hyp_3354⟩ := h_mem_hyp_2806
    have h_lt_hyp_808 := mem_connectedComponentIn hp
    have h_step_hyp_16948 : complexAnalyticDef_60 a⁻¹ (complexAnalyticDef_60 a p) = p := by
      rw [← complex_analytic_eq_of_det_lem_12 matrix_eq_zero_lem_168 a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, det_ne_zero_lem_74 matrix_eq_zero_lem_168]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact complex_analytic_mem_lem_56 matrix_eq_zero_lem_168 hS (Γ.inv_mem ha) (h_mem_hyp_3354 p h_lt_hyp_808) (by rw [h_step_hyp_16948]; exact h_lt_hyp_808) hy

private lemma analytic_eq_lem_8 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (hS : AnalyticMvpolyPolyStruct h S Γ) {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (h_log_height_hyp_40 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => IsAbsEqPred26 γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (complexAnalyticDef_36 γ) (σ w).1 := ((matrix_eq_zero_lem_168 g (σ w).1).2 γ ((hS.mem _ (h_log_height_hyp_40 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (complexAnalyticDef_36 γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : TensorLiouvilleUltraNs g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : TensorLiouvilleUltraNs g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := complexAnalyticDef_36 γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma complex_analytic_mem_of_analytic_lem_2 (matrix_eq_zero_lem_168 : IsComplexAnalyticEqPred162) (hS : AnalyticMvpolyPolyStruct h S Γ) {p : WittSubspaceNs134 g d e} {γ : IsMultiplicativeSpectrumPoint g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → TensorLiouvilleUltraNs g e} {polynomial_rings_lt_lem_158 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball polynomial_rings_lt_lem_158 r)) (h_log_height_hyp_40 : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ S)
    {abelianHeightsDef_260 : d → ℂ} (hw1 : abelianHeightsDef_260 ∈ ball polynomial_rings_lt_lem_158 r) (h1 : (abelianHeightsDef_260, IsAbsEqPred26 γ (σ abelianHeightsDef_260)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (w, IsAbsEqPred26 γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => complexAnalyticDef_60 γ (w, σ w)) (ball polynomial_rings_lt_lem_158 r) :=
    (cont_prop_lem_34 matrix_eq_zero_lem_168 hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) h_log_height_hyp_40
  have hsub : (fun w => complexAnalyticDef_60 γ (w, σ w)) '' ball polynomial_rings_lt_lem_158 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.schemes_curves_eq_lem_248 γ hγ _ (h_log_height_hyp_40 w hw)
  have := ((convex_ball polynomial_rings_lt_lem_158 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h_eq_hyp_8490 : complexAnalyticDef_60 γ (abelianHeightsDef_260, σ abelianHeightsDef_260) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h_eq_hyp_8490] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem complex_analytic_eq_lem_948 : IsComplexAnalyticEqPred178 := by
  intro matrix_eq_zero_lem_168 g d e _ _ h S Γ hS p hp
  classical
  refine ⟨artin_galois_exists_of_submodule_lem matrix_eq_zero_lem_168 hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro polynomial_rings_lt_lem_158 hw0
    obtain ⟨r, hr, 𝓑, hfin, h_step_hyp_7254, hcov⟩ := hS.loc polynomial_rings_lt_lem_158 hw0
    let good : ((d → ℂ) → TensorLiouvilleUltraNs g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball polynomial_rings_lt_lem_158 r, (w, IsAbsEqPred26 γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → TensorLiouvilleUltraNs g e) → IsMultiplicativeSpectrumPoint g := fun σ => if hg : good σ then hg.choose else 1
    have h_mem_hyp_3572 : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball polynomial_rings_lt_lem_158 r, (w, IsAbsEqPred26 (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => IsAbsEqPred26 (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨h_step_hyp_19880, hg⟩, rfl⟩
      obtain ⟨hγ, abelianHeightsDef_260, hw1, h1⟩ := h_mem_hyp_3572 σ hg
      exact ⟨analytic_eq_lem_8 matrix_eq_zero_lem_168 hS hγ (h_step_hyp_7254 σ h_step_hyp_19880).1 (h_step_hyp_7254 σ h_step_hyp_19880).2,
        complex_analytic_mem_of_analytic_lem_2 matrix_eq_zero_lem_168 hS hγ (h_step_hyp_7254 σ h_step_hyp_19880).1 (h_step_hyp_7254 σ h_step_hyp_19880).2 hw1 h1⟩
    · intro q hq polynomial_rings_eq_lem_774
      obtain ⟨γ, hγ, σ, h_step_hyp_19880, h_step_hyp_36272⟩ := hcov q (hCS hq) polynomial_rings_eq_lem_774
      have hg : good σ := ⟨γ, hγ, q.1, polynomial_rings_eq_lem_774, by rw [← h_step_hyp_36272]; exact hq⟩
      obtain ⟨h_coeff_hyp_50, abelianHeightsDef_260, hw1, h1⟩ := h_mem_hyp_3572 σ hg
      have h_eq_hyp_446 := complex_analytic_mem_of_analytic_lem_2 matrix_eq_zero_lem_168 hS h_coeff_hyp_50 (h_step_hyp_7254 σ h_step_hyp_19880).1 (h_step_hyp_7254 σ h_step_hyp_19880).2 hw1 h1
      have hden : IsAnalyticLtPred (pick σ) (σ q.1).1 :=
        (hS.mem _ ((h_step_hyp_7254 σ h_step_hyp_19880).2 q.1 polynomial_rings_eq_lem_774)).2 _ h_coeff_hyp_50
      have matrix_linear_mem_of_ideal_lem_42 : complexAnalyticDef_60 (γ * (pick σ)⁻¹) (q.1, IsAbsEqPred26 (pick σ) (σ q.1)) = q := by
        have := complex_analytic_eq_of_det_lem_12 matrix_eq_zero_lem_168 (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show complexAnalyticDef_60 _ (complexAnalyticDef_60 (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl h_step_hyp_36272.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h_coeff_hyp_50)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => complex_analytic_mem_lem_56 matrix_eq_zero_lem_168 hS hδ (h_eq_hyp_446 q.1 polynomial_rings_eq_lem_774)
        (by rw [matrix_linear_mem_of_ideal_lem_42]; exact hq) hy⟩, _, ⟨σ, ⟨h_step_hyp_19880, hg⟩, rfl⟩, (congrArg Prod.snd matrix_linear_mem_of_ideal_lem_42).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end PureShimura.ComplexAnalyticNs6
