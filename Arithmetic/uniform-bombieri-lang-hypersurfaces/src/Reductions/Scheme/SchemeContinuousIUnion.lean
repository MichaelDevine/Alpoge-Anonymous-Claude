import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafContinuous2
import Reductions.Scheme.SchemeSheafFinsetSubset
import Reductions.Scheme.SchemeSheafContinuousNonempty
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_lem_18665 {X : Type*} [TopologicalSpace X] [QuasiSober X]
    {V : Set X} (h : ∀ C ∈ irreducibleComponents X, ∀ η : X, IsGenericPoint η C → η ∈ V) :
    Dense V := by
  intro x
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have aux_sym_446 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hirr aux_sym_446
  have hmem : η ∈ V :=
    h _ (irreducibleComponent_mem_irreducibleComponents x) η hη
  have hx : x ∈ closure ({η} : Set X) := by
    have aux_sym_600 : closure ({η} : Set X) = irreducibleComponent x := hη
    rw [aux_sym_600]
    exact mem_irreducibleComponent
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hx

theorem aux_mem_lem_405 {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hUo : IsOpen U) (aux_sym_6465 : Dense U)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    η ∈ U := by
  obtain ⟨y, h_step_32025, hyU⟩ := aux_nonempty_lem_103 aux_sym_6465 hC
  have hy : y ∈ closure ({η} : Set X) := by
    have aux_sym_600 : closure ({η} : Set X) = C := hη
    rw [aux_sym_600]
    exact h_step_32025
  obtain ⟨z, h_step_25586, hz⟩ := mem_closure_iff.mp hy U hUo hyU
  rw [Set.mem_singleton_iff] at hz
  exact hz ▸ h_step_25586

theorem of_continuous_lem_13 {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {f : X → W} (hf : Continuous f) {C : Set X} {η : X} (hη : IsGenericPoint η C)
    (aux_sym_446 : IsClosed (f '' C)) :
    IsGenericPoint (f η) (f '' C) := by
  have aux_sym_600 : closure ({η} : Set X) = C := hη
  have h_step_31853 : η ∈ C := by
    rw [← aux_sym_600]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  show closure ({f η} : Set W) = f '' C
  apply Set.Subset.antisymm
  · exact aux_sym_446.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨η, h_step_31853, rfl⟩)
  · have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
      image_closure_subset_closure_image hf
    rw [Set.image_singleton] at hcont
    rw [← aux_sym_600]
    exact hcont

theorem mem_of_i_union_lem_3 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (h_step_51652 : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have aux_sym_600 : closure ({η} : Set X) = C := hη
  have h_step_31853 : η ∈ C := by
    rw [← aux_sym_600]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have hmem : f η ∈ ⋃₀ F := by
    rw [h_step_51652]
    exact ⟨η, rfl⟩
  obtain ⟨Z, h_step_27221, aux_sym_5944⟩ := hmem
  refine ⟨Z, h_step_27221, ?_⟩
  have h_step_15360 : Z ∈ irreducibleComponents W := hF Z h_step_27221
  have h_step_22980 : IsClosed Z := isClosed_of_mem_irreducibleComponents Z h_step_15360
  have h_step_36534 : Z ⊆ Set.range f := by
    intro w hw
    rw [← h_step_51652]
    exact ⟨Z, h_step_27221, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    aux_lem_27090 hf h_step_36534 h_step_15360.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← aux_sym_600]
    exact (h_step_22980.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr aux_sym_5944)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have h_step_5657 : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset h_step_36534]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    of_continuous_lem_13 hf.continuous hη (by rw [h_step_5657]; exact h_step_22980)
  rwa [h_step_5657] at hgen

theorem aux_mem_lem_750 {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsOpenEmbedding f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ D ∈ irreducibleComponents W, IsGenericPoint (f η) D := by
  have aux_sym_600 : closure ({η} : Set X) = C := hη
  have hmax : ∀ E : Set W, IsIrreducible E → closure ({f η} : Set W) ⊆ E →
      E ⊆ closure ({f η} : Set W) := by
    intro E hE hsub
    have h_step_51969 : f η ∈ E := hsub (subset_closure (Set.mem_singleton_iff.mpr rfl))
    have aux_sym_8036 : (E ∩ Set.range f).Nonempty := ⟨f η, h_step_51969, ⟨η, rfl⟩⟩
    have h_step_55409 : E ⊆ closure (E ∩ Set.range f) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hE.2 hf.isOpen_range aux_sym_8036
    have hpre : IsPreirreducible (f ⁻¹' E) := hE.2.preimage hf
    have h_step_30323 : η ∈ f ⁻¹' E := h_step_51969
    have h_step_25817 : IsIrreducible (closure (f ⁻¹' E)) :=
      ⟨⟨η, subset_closure h_step_30323⟩, hpre.closure⟩
    have h_step_30178 : C ⊆ closure (f ⁻¹' E) := by
      rw [← aux_sym_600]
      exact closure_mono (Set.singleton_subset_iff.mpr h_step_30323)
    have h_step_14939 : closure (f ⁻¹' E) ⊆ C := hC.2 h_step_25817 h_step_30178
    have h1 : E ∩ Set.range f ⊆ f '' C := by
      rintro w ⟨h_step_5862, x, rfl⟩
      exact ⟨x, h_step_14939 (subset_closure h_step_5862), rfl⟩
    have h2 : f '' C ⊆ closure ({f η} : Set W) := by
      have hcont : f '' closure ({η} : Set X) ⊆ closure (f '' ({η} : Set X)) :=
        image_closure_subset_closure_image hf.continuous
      rw [Set.image_singleton] at hcont
      rw [← aux_sym_600]
      exact hcont
    calc E ⊆ closure (E ∩ Set.range f) := h_step_55409
      _ ⊆ closure (f '' C) := closure_mono h1
      _ ⊆ closure (closure ({f η} : Set W)) := closure_mono h2
      _ = closure ({f η} : Set W) := closure_closure
  exact ⟨closure ({f η} : Set W),
    ⟨isIrreducible_singleton.closure, fun E hE hsub => hmax E hE hsub⟩, rfl⟩

theorem scheme_lem_44 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] (S : AuxNs2614 k Y aux_sym_9633) :
    AlgebraicGeometry.IsOpenImmersion S.auxDef_5448 := by
  have h0 : CategoryTheory.IsIso
      (Limits.coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) :=
    (Limits.coprod.rightUnitor (S.schemeDef_270 0)).isIso_inv
  have hiso : CategoryTheory.IsIso S.auxDef_5448 := by
    rw [AuxNs2614.aux_eq_lem_12772]
    infer_instance
  infer_instance

private theorem le_of_scheme_lem_29 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    (S : AuxNs2614 k Y aux_sym_9633)
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (n : ℕ) :
    n ≤ S.aux_sym_272 → ∀ (C : Set ↥(S.schemeDef_270 n)),
      C ∈ irreducibleComponents ↥(S.schemeDef_270 n) → ∀ η : ↥(S.schemeDef_270 n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.schemeDef_270 0),
        IsGenericPoint ((S.auxDef_5199 n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.aux_sym_272 := hn
    obtain ⟨C', hC', h_step_41060, -⟩ :=
      AuxNs3914.aux_mem_lem_1344 S.auxDef_5775 (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, h_step_33131⟩ := ih (le_of_lt hm) C' hC' ((S.auxDef_9120 m).base η) h_step_41060
    exact ⟨D, hD, h_step_33131⟩

theorem aux_lem_12529 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_188 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := of_scheme_lem_429 aux_sym_9633
  apply aux_lem_18665
  intro C hC η hη
  obtain ⟨Z, aux_sym_5944, h_step_37000⟩ :=
    mem_of_i_union_lem_3
      (of_scheme_lem_70 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i)
      (subset_of_scheme_lem_3 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i)
      (i_union_of_scheme_lem A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i hi).symm hC hη
  have hZc := subset_of_scheme_lem_3 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 i aux_sym_5944
  obtain ⟨D, hD, h_step_33131⟩ :=
    le_of_scheme_lem_29 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
      (fun j hj =>
        of_scheme_lem_173 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) j hj)
      i (le_of_lt hi) Z hZc _ h_step_37000
  have := scheme_lem_44 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
  obtain ⟨E, hE, h_step_27589⟩ :=
    aux_mem_lem_750
      (Scheme.Hom.isOpenEmbedding
        (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5448)
      hD h_step_33131
  have h_step_39047 : Dense ((aux_sym_9633.smoothLocus : Set ↥Y)) := aux_sym_9633.dense_smoothLocus_of_perfectField
  have hmem := aux_mem_lem_405
    (U := (aux_sym_9633.smoothLocus : Set ↥Y)) (aux_sym_9633.smoothLocus).isOpen h_step_39047 hE h_step_27589
  rw [Set.mem_preimage, AuxNs2614.aux_eq_lem_15996]
  exact hmem

end AuxNs6572

end
