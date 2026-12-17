import Mathlib

namespace IsOpenMap

theorem aux_mem_lem_1534 {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hopen : IsOpenMap f) (hinj : Function.Injective f)
    {a b : A} (h : f b ∈ closure ({f a} : Set B)) : b ∈ closure ({a} : Set A) := by
  rw [mem_closure_iff]
  intro O hO hbO
  obtain ⟨y, h_step_24888, hy⟩ := (mem_closure_iff.mp h) (f '' O) (hopen O hO) ⟨b, hbO, rfl⟩
  obtain ⟨z, h_step_27609, hz⟩ := h_step_24888
  rw [Set.mem_singleton_iff] at hy
  have hza : z = a := hinj (hz.trans hy)
  have h_step_15612 : a ∈ O := by rw [← hza]; exact h_step_27609
  exact ⟨a, h_step_15612, rfl⟩

end IsOpenMap

namespace AuxNs6572

section h_step_48444

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem aux_lem_32559 {S U : Set X} (hS : IsIrreducible S) (hU : IsOpen U)
    (aux_sym_8036 : (S ∩ U).Nonempty) : IsIrreducible (S ∩ U) := by
  refine ⟨aux_sym_8036, ?_⟩
  rintro u v hu aux_sym_6589 ⟨a, ⟨haS, haU⟩, hau⟩ ⟨b, ⟨h_step_23559, h_step_5851⟩, hbv⟩
  obtain ⟨c, h_step_13127, hc⟩ := hS.2 (U ∩ u) (U ∩ v) (hU.inter hu) (hU.inter aux_sym_6589)
    ⟨a, haS, haU, hau⟩ ⟨b, h_step_23559, h_step_5851, hbv⟩
  exact ⟨c, ⟨h_step_13127, hc.1.1⟩, hc.1.2, hc.2.2⟩

theorem aux_eq_lem_4302 {S U : Set X} (hS : IsClosed S) (hirr : IsIrreducible S)
    (hU : IsOpen U) (aux_sym_8036 : (S ∩ U).Nonempty) : closure (S ∩ U) = S := by
  apply Set.Subset.antisymm
  · exact hS.closure_subset_iff.mpr Set.inter_subset_left
  · intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨c, h_step_13127, hc⟩ := hirr.2 o U ho hU ⟨x, hx, hxo⟩ aux_sym_8036
    exact ⟨c, hc.1, h_step_13127, hc.2⟩

theorem aux_lem_15791 {f : Y → X} (hf : Topology.IsEmbedding f)
    {T : Set X} (hT : IsIrreducible T) (h_step_19766 : T ⊆ Set.range f) :
    IsIrreducible (f ⁻¹' T) := by
  obtain ⟨t, ht⟩ := hT.1
  obtain ⟨y, rfl⟩ := h_step_19766 ht
  refine ⟨⟨y, ht⟩, ?_⟩
  rintro u v hu aux_sym_6589 ⟨a, h_step_22780, hau⟩ ⟨b, h_step_6004, hbv⟩
  obtain ⟨u', hu', rfl⟩ := hf.toIsInducing.isOpen_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := hf.toIsInducing.isOpen_iff.mp aux_sym_6589
  obtain ⟨c, h_step_14040, hcu, h_step_8070⟩ := hT.2 u' v' hu' hv' ⟨f a, h_step_22780, hau⟩ ⟨f b, h_step_6004, hbv⟩
  obtain ⟨z, rfl⟩ := h_step_19766 h_step_14040
  exact ⟨z, h_step_14040, hcu, h_step_8070⟩

theorem aux_lem_6185 {f : Y → X} (hf : Topology.IsInducing f)
    {ξ : X} {T : Set X} (h : IsGenericPoint ξ T) {y : Y} (hy : f y = ξ) :
    IsGenericPoint y (f ⁻¹' T) := by
  have h2 : closure ({y} : Set Y) = f ⁻¹' closure (f '' ({y} : Set Y)) :=
    hf.closure_eq_preimage_closure_image _
  rw [Set.image_singleton, hy, IsGenericPoint.def h] at h2
  exact h2

theorem aux_lem_7632 {f : Y → X}
    (hf : Topology.IsClosedEmbedding f) {y : Y} {T : Set Y} (h : IsGenericPoint y T) :
    IsGenericPoint (f y) (f '' T) := by
  have hyT : y ∈ T := IsGenericPoint.mem h
  show closure ({f y} : Set X) = f '' T
  apply Set.Subset.antisymm
  · have aux_sym_446 : IsClosed (f '' T) := by
      rw [← IsGenericPoint.def h]
      exact hf.isClosedMap _ isClosed_closure
    exact aux_sym_446.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨y, hyT, rfl⟩)
  · have h2 : f '' closure ({y} : Set Y) ⊆ closure (f '' ({y} : Set Y)) :=
      image_closure_subset_closure_image hf.continuous
    rw [Set.image_singleton] at h2
    rw [← IsGenericPoint.def h]
    exact h2

theorem aux_lem_20380 {f : X → Y} (hcont : Continuous f) {S : Set X} {ξ : X}
    (hξ : IsGenericPoint ξ S) : closure (f '' S) = closure ({f ξ} : Set Y) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_closure
    have hsub := image_closure_subset_closure_image (f := f) (s := ({ξ} : Set X)) hcont
    rw [Set.image_singleton] at hsub
    rw [← hξ]
    exact hsub
  · refine closure_mono ?_
    refine Set.singleton_subset_iff.2 ⟨ξ, ?_, rfl⟩
    rw [← hξ]
    exact subset_closure rfl

theorem i_union_lem_11 {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.NoetherianSpace Z] (C : Set (Set Z))
    (hdisj : ∀ S ∈ C, ∀ W ∈ irreducibleComponents Z, W ∉ C → Disjoint S W) :
    IsOpen (⋃₀ C) := by
  have hcomp : (irreducibleComponents Z).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents Z \ C).Finite := hcomp.subset Set.sdiff_subset
  have hclosed : IsClosed (⋃₀ (irreducibleComponents Z \ C)) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion fun i hi => isClosed_of_mem_irreducibleComponents i hi.1
  have heq : ⋃₀ C = (⋃₀ (irreducibleComponents Z \ C))ᶜ := by
    apply Set.Subset.antisymm
    · rintro x ⟨S, hSC, hxS⟩
      have hx : x ∉ ⋃₀ (irreducibleComponents Z \ C) := by
        rintro ⟨W, ⟨hW, h_step_28534⟩, hxW⟩
        exact Set.disjoint_left.mp (hdisj S hSC W hW h_step_28534) hxS hxW
      exact hx
    · intro x hx
      rw [Set.mem_compl_iff] at hx
      by_cases hmem : irreducibleComponent x ∈ C
      · exact Set.mem_sUnion_of_mem mem_irreducibleComponent hmem
      · exact absurd (Set.mem_sUnion_of_mem mem_irreducibleComponent
          (Set.mem_sdiff_of_mem (irreducibleComponent_mem_irreducibleComponents x) hmem)) hx
  rw [heq]
  exact hclosed.isOpen_compl

end h_step_48444

section h_step_614

open AlgebraicGeometry

theorem comap_eq_of_scheme_sheaf_lem_187 {X Y : Scheme} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set X) = f.base ⁻¹' (I.support : Set Y) :=
  congrArg (fun s : TopologicalSpace.Closeds X => (s : Set X))
    (Scheme.IdealSheafData.support_comap I f)

theorem comap_eq_of_scheme_sheaf_lem_174 {X : Scheme} (I : X.IdealSheafData) (U : X.Opens)
    (h : Disjoint (U : Set X) (I.support : Set X)) : I.comap U.ι = ⊤ := by
  have hempty : ((I.comap U.ι).support : Set U) = ∅ := by
    rw [comap_eq_of_scheme_sheaf_lem_187]
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hxU : U.ι.base x ∈ (U : Set X) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp h hxU hx
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  exact SetLike.ext' hempty

end h_step_614

end AuxNs6572
