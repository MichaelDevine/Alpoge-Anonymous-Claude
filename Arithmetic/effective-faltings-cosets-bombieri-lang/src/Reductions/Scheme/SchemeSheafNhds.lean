import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem of_scheme_lem_479 {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem mem_of_scheme_lem_8
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have h_step_40295 : IsIrreducible C := hC.1
  have h_step_20122 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have h_step_42087 : closure C = C :=
    subset_antisymm (h_step_20122 h_step_40295.closure subset_closure) subset_closure
  have h_step_36440 : IsClosed C := by rw [← h_step_42087]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober h_step_40295 h_step_36440
  have aux_sym_600 : closure ({η} : Set ↥X) = C := hη
  have h_step_31853 : η ∈ C := by rw [← aux_sym_600]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← aux_sym_600]
      intro w hw
      have aux_sym_5848 := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at aux_sym_5848
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ h_step_31853)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', h_step_17030, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp h_step_17030
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← aux_sym_600]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := h_step_20122 isIrreducible_singleton.closure h2
    have h_step_22346 : x' ∈ C := h3 (subset_closure rfl)
    have h_step_20621 : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [aux_sym_600]; exact h_step_22346)
    have hA : nhds x' ≤ nhds η := h_step_17030
    have hB : nhds η ≤ nhds x' := h_step_20621
    have h_step_35346 : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := h_step_35346.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z aux_sym_5944 hsub
  have hZ' : IsIrreducible Z := aux_sym_5944
  have h_step_6494 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (h_step_6494 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem comap_eq_of_scheme_sheaf_lem {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace AuxNs2963

theorem comap_of_scheme_sheaf_lem_112 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : AuxNs2963 I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    AuxNs2963 (I.comap f) := by
  intro T hT hsub
  have h_step_6494 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, h_step_14262, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub h_step_14262
    rw [comap_eq_of_scheme_sheaf_lem f I] at hx
    exact hx
  exact hI _ (mem_of_scheme_lem_8 f hf hT) h_step_6494

theorem comap_of_scheme_sheaf_lem_103 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : AuxNs2963 I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    AuxNs2963 (I.comap f) :=
  hI.comap_of_scheme_sheaf_lem_112 f (of_scheme_lem_479 f)

theorem comap_of_scheme_sheaf_lem_82 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : AuxNs2963 I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    AuxNs2963 (I.comap f) :=
  hI.comap_of_scheme_sheaf_lem_112 f f.isOpenEmbedding.generalizingMap

end AuxNs2963

theorem mem_of_scheme_lem_4
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  mem_of_scheme_lem_8 f (of_scheme_lem_479 f) hC

end AuxNs6572
