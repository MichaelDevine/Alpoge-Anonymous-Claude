import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_1062 {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem schemes_curves_mem_of_scheme_lem_10
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have h_step_hyp_45642 : IsIrreducible C := hC.1
  have h_step_hyp_22746 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have h_subset_hyp_198 : closure C = C :=
    subset_antisymm (h_step_hyp_22746 h_step_hyp_45642.closure subset_closure) subset_closure
  have h_closed_hyp_86 : IsClosed C := by rw [← h_subset_hyp_198]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober h_step_hyp_45642 h_closed_hyp_86
  have val_fld_128 : closure ({η} : Set ↥X) = C := hη
  have h_mem_hyp_2474 : η ∈ C := by rw [← val_fld_128]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← val_fld_128]
      intro w hw
      have core_arithmetic_exists_lem_718 := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at core_arithmetic_exists_lem_718
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ h_mem_hyp_2474)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', h_step_hyp_19252, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp h_step_hyp_19252
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← val_fld_128]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := h_step_hyp_22746 isIrreducible_singleton.closure h2
    have h_mem_hyp_1794 : x' ∈ C := h3 (subset_closure rfl)
    have h_step_hyp_23304 : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [val_fld_128]; exact h_mem_hyp_1794)
    have hA : nhds x' ≤ nhds η := h_step_hyp_19252
    have hB : nhds η ≤ nhds x' := h_step_hyp_23304
    have h_mem_hyp_2722 : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := h_mem_hyp_2722.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z IsConvexMeasureExistsPred82 hsub
  have hZ' : IsIrreducible Z := IsConvexMeasureExistsPred82
  have h_step_hyp_7400 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (h_step_hyp_7400 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem supp_eq_of_ideal_scheme_lem {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace SchemesCurvesNs420

theorem schemes_curves_prop_of_ideal_scheme_lem_578 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    SchemesCurvesNs420 (I.comap f) := by
  intro T hT hsub
  have h_step_hyp_7400 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, h_step_hyp_16180, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub h_step_hyp_16180
    rw [supp_eq_of_ideal_scheme_lem f I] at hx
    exact hx
  exact hI _ (schemes_curves_mem_of_scheme_lem_10 f hf hT) h_step_hyp_7400

theorem schemes_curves_prop_of_ideal_scheme_lem_542 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    SchemesCurvesNs420 (I.comap f) :=
  hI.schemes_curves_prop_of_ideal_scheme_lem_578 f (schemes_curves_eq_of_scheme_lem_1062 f)

theorem schemes_curves_prop_of_ideal_scheme_lem_424 {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : SchemesCurvesNs420 I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    SchemesCurvesNs420 (I.comap f) :=
  hI.schemes_curves_prop_of_ideal_scheme_lem_578 f f.isOpenEmbedding.generalizingMap

end SchemesCurvesNs420

theorem schemes_curves_mem_of_scheme_lem_2
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  schemes_curves_mem_of_scheme_lem_10 f (schemes_curves_eq_of_scheme_lem_1062 f) hC

end SchemesCurvesNs936
