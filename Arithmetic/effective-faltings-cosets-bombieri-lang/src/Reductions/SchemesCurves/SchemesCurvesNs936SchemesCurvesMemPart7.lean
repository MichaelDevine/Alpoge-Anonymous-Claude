import Mathlib

namespace SchemesCurvesNs936

open Set TopologicalSpace

theorem schemes_curves_mem_of_closed_irred_lem {X : Type*} [TopologicalSpace X]
    {T V : Set X} (hT : IsIrreducible T) (h_closed_hyp_58 : IsClosed T) (hV : IsOpen V)
    (h_nonempty_hyp_18 : V.Nonempty) (h_mem_hyp_3372 : V ⊆ T) : T ∈ irreducibleComponents X := by
  refine ⟨hT, ?_⟩
  intro S hS hTS
  show S ⊆ T
  intro s hs
  have h_le_hyp_5670 : (S ∩ V).Nonempty := by
    obtain ⟨w, hw⟩ := h_nonempty_hyp_18
    exact ⟨w, hTS (h_mem_hyp_3372 hw), hw⟩
  have mvpoly_poly_supp_mem_lem_114 : s ∈ closure V := by
    rw [mem_closure_iff]
    intro o ho hso
    obtain ⟨z, _, hz⟩ := hS.2 o V ho hV ⟨s, hs, hso⟩ h_le_hyp_5670
    exact ⟨z, hz⟩
  have hsub : closure V ⊆ T := by
    rw [← h_closed_hyp_58.closure_eq]
    exact closure_mono h_mem_hyp_3372
  exact hsub mvpoly_poly_supp_mem_lem_114

theorem irred_prop_lem_2 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsInducing f) {T : Set W}
    (hT : IsIrreducible T) (h_le_hyp_5486 : T ⊆ Set.range f) : IsIrreducible (f ⁻¹' T) := by
  obtain ⟨t, ht⟩ := hT.nonempty
  obtain ⟨x0, hx0⟩ := h_le_hyp_5486 ht
  subst hx0
  refine ⟨⟨x0, ht⟩, ?_⟩
  intro u v hu core_arithmetic_eq_lem_15176 hu' hv'
  obtain ⟨U, hU, rfl⟩ := hf.isOpen_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.mp core_arithmetic_eq_lem_15176
  obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := hu'
  obtain ⟨b, hb1, hb2⟩ := hv'
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := hT.2 U V hU hV ⟨f a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ ⟨f b, hb1, hb2⟩
  obtain ⟨y, rfl⟩ := h_le_hyp_5486 hw1
  exact ⟨y, hw1, core_arithmetic_exists_lem_718⟩

theorem closed_prop_lem_8 {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsClosed (⋃₀ 𝒜) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents ..
  have hsub : 𝒜 ⊆ irreducibleComponents X := fun C hC => h𝒜 C hC
  rw [Set.sUnion_eq_biUnion]
  exact (hfin.subset hsub).isClosed_biUnion
    (fun C hC => isClosed_of_mem_irreducibleComponents _ (h𝒜 C hC))

theorem schemes_curves_prop_lem_1514 {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X]
    (hsep : ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
      (C₁ ∩ C₂).Nonempty → C₁ = C₂)
    {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsOpen (⋃₀ 𝒜) := by
  have key : (⋃₀ 𝒜)ᶜ = ⋃₀ (irreducibleComponents X \ 𝒜) := by
    apply Set.Subset.antisymm
    · intro y hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩,
        mem_irreducibleComponent ..⟩
      intro hmem
      exact hy ⟨irreducibleComponent y, hmem, mem_irreducibleComponent ..⟩
    · intro y hyc
      obtain ⟨C, ⟨hC, hCA⟩, h_step_hyp_36306⟩ := hyc
      show y ∉ ⋃₀ 𝒜
      intro hy
      obtain ⟨D, hD, h_mem_hyp_2138⟩ := hy
      have heq : C = D := hsep C hC D (h𝒜 D hD) ⟨y, h_step_hyp_36306, h_mem_hyp_2138⟩
      rw [heq] at hCA
      exact hCA hD
  rw [← isClosed_compl_iff, key]
  exact closed_prop_lem_8 (fun C hC => hC.1)

theorem schemes_curves_eq_of_scheme_lem_1096 (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    {x : X} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  have := hX x
  obtain ⟨ξ₁, hg₁⟩ := QuasiSober.sober h₁.1 (isClosed_of_mem_irreducibleComponents _ h₁)
  obtain ⟨ξ₂, hg₂⟩ := QuasiSober.sober h₂.1 (isClosed_of_mem_irreducibleComponents _ h₂)
  have h_step_hyp_42484 : closure {ξ₁} = C₁ := hg₁
  have h_step_hyp_55156 : closure {ξ₂} = C₂ := hg₂
  have hrange : Set.range (X.fromSpecStalk x).base = {y | y ⤳ x} :=
    AlgebraicGeometry.Scheme.range_fromSpecStalk ..
  have hm₁ : ξ₁ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [h_step_hyp_42484]; exact hx₁)
  have hm₂ : ξ₂ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [h_step_hyp_55156]; exact hx₂)
  have hcont : Continuous (X.fromSpecStalk x).base := (X.fromSpecStalk x).continuous
  have h_irred_hyp_18 : IsIrreducible (Set.univ : Set (PrimeSpectrum (X.presheaf.stalk x))) :=
    IrreducibleSpace.isIrreducible_univ ..
  have h_step_hyp_6472 : IsIrreducible (Set.range (X.fromSpecStalk x).base) := by
    rw [← Set.image_univ]
    exact h_irred_hyp_18.image _ hcont.continuousOn
  have polynomial_rings_eq_lem_148 : IsIrreducible (closure (Set.range (X.fromSpecStalk x).base)) := h_step_hyp_6472.closure
  have hs₁ : C₁ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← h_step_hyp_42484]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₁)
  have hs₂ : C₂ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← h_step_hyp_55156]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₂)
  have e₁ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₁ := h₁.2 polynomial_rings_eq_lem_148 hs₁
  have e₂ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₂ := h₂.2 polynomial_rings_eq_lem_148 hs₂
  exact Set.Subset.antisymm (hs₁.trans e₂) (hs₂.trans e₁)

theorem disjoint_prop_of_scheme_lem (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    (coeff_ne_zero_of_val_lem : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact coeff_ne_zero_of_val_lem (schemes_curves_eq_of_scheme_lem_1096 X hX h₁ h₂ hx₁ hx₂)

end SchemesCurvesNs936
