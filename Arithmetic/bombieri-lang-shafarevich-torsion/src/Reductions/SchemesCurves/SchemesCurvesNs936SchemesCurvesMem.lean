import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_mem_of_scheme_lem_40
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hcont : Continuous (fun x : ↥X => f x) := f.base.hom.continuous
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have val_fld_128 : closure ({η} : Set ↥Y) = C := hη
    have h_step_hyp_59856 : (fun x : ↥X => f x) x ∈ closure ({η} : Set ↥Y) := by
      rw [val_fld_128]
      exact hx
    have hspec : η ⤳ (fun x : ↥X => f x) x := specializes_iff_mem_closure.mpr h_step_hyp_59856
    obtain ⟨x', h_step_hyp_7388, hfx'⟩ := hf hspec
    refine ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      ?_, ?_⟩
    · have hsub : closure ({x'} : Set ↥X) ⊆ irreducibleComponent x' :=
        closure_minimal (Set.singleton_subset_iff.2 mem_irreducibleComponent)
          isClosed_irreducibleComponent
      exact hsub (specializes_iff_mem_closure.mp h_step_hyp_7388)
    · have hsub : C ⊆ closure ((fun x : ↥X => f x) '' irreducibleComponent x') := by
        rw [← val_fld_128]
        refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
        exact subset_closure ⟨x', mem_irreducibleComponent, hfx'⟩
      have hirr : IsIrreducible (closure ((fun x : ↥X => f x) '' irreducibleComponent x')) :=
        (isIrreducible_irreducibleComponent.image (fun x : ↥X => f x)
          hcont.continuousOn).closure
      exact Set.Subset.antisymm (hC.2 hirr hsub) hsub
  · rintro ⟨C', -, h_mem_hyp_1372, rfl⟩
    exact subset_closure ⟨x, h_mem_hyp_1372, rfl⟩

theorem abs_mem_of_scheme_lem
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_mem_hyp_1372, polynomial_rings_eq_lem_148⟩ :=
      (schemes_curves_mem_of_scheme_lem_40 f hf hC x).1 hx
    exact ⟨C', ⟨hC', polynomial_rings_eq_lem_148⟩, h_mem_hyp_1372⟩
  · obtain ⟨C', ⟨hC', polynomial_rings_eq_lem_148⟩, h_mem_hyp_1372⟩ := hx
    exact (schemes_curves_mem_of_scheme_lem_40 f hf hC x).2
      ⟨C', hC', h_mem_hyp_1372, polynomial_rings_eq_lem_148⟩

theorem schemes_curves_mem_of_scheme_lem_20
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hf : GeneralizingMap (fun x : ↥X => f x) :=
    AlgebraicGeometry.Flat.generalizingMap (f := f)
  exact schemes_curves_mem_of_scheme_lem_40 f hf hC x

theorem abs_mem_of_scheme_lem_4
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_mem_hyp_1372, polynomial_rings_eq_lem_148⟩ :=
      (schemes_curves_mem_of_scheme_lem_20 f hC x).1 hx
    exact ⟨C', ⟨hC', polynomial_rings_eq_lem_148⟩, h_mem_hyp_1372⟩
  · obtain ⟨C', ⟨hC', polynomial_rings_eq_lem_148⟩, h_mem_hyp_1372⟩ := hx
    exact (schemes_curves_mem_of_scheme_lem_20 f hC x).2 ⟨C', hC', h_mem_hyp_1372, polynomial_rings_eq_lem_148⟩

end SchemesCurvesNs936
