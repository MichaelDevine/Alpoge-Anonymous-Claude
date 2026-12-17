import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_nonempty_lem_103
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_step_30417 : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have h_step_40295 : IsIrreducible C := hC.1
  have h_step_31528 : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact h_step_30417.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have h_step_12988 : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have h_step_6494 : C ⊆ ⋃₀ (↑h_step_30417.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, h_step_30659⟩ := isIrreducible_iff_sUnion_isClosed.mp h_step_40295 h_step_30417.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (h_step_30417.mem_toFinset.mp hz).1) h_step_6494
    have hz' : z ∈ irreducibleComponents X \ {C} := h_step_30417.mem_toFinset.mp hz
    have h_step_55387 : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 h_step_55387 h_step_30659
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC h_step_30659))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp h_step_12988
  have h_step_25699 : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra h_step_32025
    have aux_sym_8036 : irreducibleComponent y ≠ C := by
      intro h
      apply h_step_32025
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => aux_sym_8036 (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ h_step_31528.isOpen_compl hxF
  exact ⟨y, h_step_25699 hyU, hyV⟩

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

variable (S : AuxNs3914 k Y aux_sym_9633)

theorem aux_sym_7417 (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base := by
  have hrange : Set.range ⇑(S.auxDef_6486 i).base
      = ((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.auxDef_6486 i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.schemeSheafDef_64 i).support.2

theorem aux_sym_4934
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) := by
  have := hN i hi
  exact S.aux_lem_21143 i inferInstance

theorem aux_lem_14645 (i : ℕ) (C : Set ↥(S.schemeDef_270 i))
    (hC : C ∈ irreducibleComponents ↥(S.schemeDef_270 i)) (hfr : C ∉ S.auxDef_7070 i)
    (η : ↥(S.schemeDef_270 i)) (hη : IsGenericPoint η C) :
    (S.auxDef_6486 i).base η ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
  intro hmem
  have h_step_19185 : closure ({η} : Set ↥(S.schemeDef_270 i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.auxDef_6486 i).base ⁻¹' ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) :=
    IsClosed.preimage (S.auxDef_6486 i).base.hom.continuous ((S.sheafDef_18 i).support).2
  have h_step_25680 : η ∈ ⇑(S.auxDef_6486 i).base ⁻¹' ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.auxDef_6486 i).base ⁻¹' ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
    rw [← h_step_19185]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_25680)
  exact hfr ((S.aux_iff_lem_1941 i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem aux_lem_22613 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i < S.aux_sym_272) :
    Set.range ⇑(S.auxDef_6486 (i + 1)).base =
      closure (⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))) := by
  have h_step_25440 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (i + 1)) := inferInstance
  have hqc := S.aux_lem_19781 i hns
  have h1 : Set.range ⇑(S.auxDef_6486 (i + 1)).base
      = ((S.schemeSheafDef_64 (i + 1)).support : Set ↥(S.aux_sym_217 (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact of_scheme_sheaf_lem_252 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i)

abbrev auxDef_6904 (i : ℕ) : (S.aux_sym_217 i).Opens := (S.sheafDef_18 i).support.compl

@[simp] theorem aux_iff_lem_1710 (i : ℕ) (x : ↥(S.aux_sym_217 i)) :
    x ∈ S.auxDef_6904 i ↔ x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := Iff.rfl

theorem aux_lem_11261 (i : ℕ) (hi : i < S.aux_sym_272) :
    CategoryTheory.IsIso (S.aux_sym_771 i ∣_ S.auxDef_6904 i) := by
  have h : AuxNs5124 (S.aux_sym_771 i) (S.sheafDef_18 i) :=
    S.aux_sym_5623.aux_lem_28122 i hi
  have h1 := h.aux_decl_105 (S.sheafDef_18 i).support.compl
  rw [scheme_comap_eq_of_sheaf_lem_6 (S.sheafDef_18 i)] at h1
  exact h1.of_scheme_sheaf_lem_145

def auxDef_6343 (i : ℕ) : (S.schemeDef_270 i).Opens :=
  (TopologicalSpace.Opens.map (S.auxDef_6486 i).base).obj (S.auxDef_6904 i)

@[simp] theorem aux_iff_lem_1059 (i : ℕ) (x : ↥(S.schemeDef_270 i)) :
    x ∈ S.auxDef_6343 i ↔
      (S.auxDef_6486 i).base x ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := Iff.rfl

theorem aux_eq_lem_10376 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i < S.aux_sym_272)
    (x : ↥(S.schemeDef_270 (i + 1)))
    (hx : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x) ∉
      ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))
    (ξ : ↥(S.schemeDef_270 i)) (hξ : ξ ⤳ (S.auxDef_9120 i).base x) :
    ∃ z : ↥(S.schemeDef_270 (i + 1)), z ⤳ x ∧ (S.auxDef_9120 i).base z = ξ := by
  classical
  have h_step_3148 : CategoryTheory.IsIso (S.aux_sym_771 i ∣_ S.auxDef_6904 i) :=
    S.aux_lem_11261 i hi
  have h_step_31363 : Continuous ⇑(S.auxDef_6486 i).base := (S.auxDef_6486 i).base.hom.continuous
  have h_step_2430 : Continuous ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base :=
    (Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base.hom.continuous
  have h_step_42416 : Continuous ⇑(CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base :=
    (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.schemeDef_270 (i + 1)),
      (S.auxDef_6486 i).base ((S.auxDef_9120 i).base w)
        = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base w) := by
    intro w
    have h2 : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base w
        = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base w := by
      rw [S.aux_eq_lem_12530 i]
    exact h2
  have h_step_31343 : Set.range ⇑(S.auxDef_6486 i).base
      = ((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_step_21002 : Set.range ⇑(S.auxDef_6486 (i + 1)).base
      = closure (⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))) :=
    S.aux_lem_22613 hN i hi
  have h_step_34652 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 (i + 1)).base :=
    S.aux_sym_7417 (i + 1)
  have h_step_28236 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base := S.aux_sym_7417 i
  have h_step_11437 : Set.range ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base
      = ((S.auxDef_6904 i : (S.aux_sym_217 i).Opens) : Set ↥(S.aux_sym_217 i)) := by
    rw [Scheme.Opens.range_ι]
  have h_step_29456 : Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base
      = ((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i : (S.aux_sym_217 (i + 1)).Opens) :
          Set ↥(S.aux_sym_217 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_step_18950 : Function.Injective ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base :=
    (Scheme.Opens.ι (S.auxDef_6904 i)).isEmbedding.injective
  have h_step_13034 : IsOpenMap ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base := by
    refine (Scheme.Opens.ι (S.auxDef_6904 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_step_11437]
    exact (S.auxDef_6904 i).2
  have h_step_47221 : ∀ w : ↥((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i).toScheme),
      (Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base w)
        = (S.aux_sym_771 i).base
          ((Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base w) := by
    intro w
    have h2 : ((S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
          Scheme.Opens.ι (S.auxDef_6904 i)).base w
        = (Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i) ≫ S.aux_sym_771 i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have h_step_50785 : ∀ y : ↥((S.auxDef_6904 i).toScheme),
      (S.aux_sym_771 i ∣_ S.auxDef_6904 i).base
          ((CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
        (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_step_29402 : ∀ w : ↥((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i).toScheme),
      (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base w) = w := by
    intro w
    have h2 : ((S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
        CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.aux_sym_217 i),
      c ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      ∃ c' : ↥(S.aux_sym_217 (i + 1)), (S.aux_sym_771 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base := by
      rw [h_step_11437]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base
      ((CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y), ?_⟩
    rw [← h_step_47221, h_step_50785, hy]
  have hK2 : ∀ c' e' : ↥(S.aux_sym_217 (i + 1)),
      (S.aux_sym_771 i).base c' ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      (S.aux_sym_771 i).base e' ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      (S.aux_sym_771 i).base e'
          ∈ closure ({(S.aux_sym_771 i).base c'} : Set ↥(S.aux_sym_217 i)) →
      e' ∈ closure ({c'} : Set ↥(S.aux_sym_217 (i + 1))) := by
    intro c' e' hc' aux_sym_7719 aux_sym_2720
    have aux_sym_1661 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base := by
      rw [h_step_29456]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base := by
      rw [h_step_29456]
      exact aux_sym_7719
    obtain ⟨w₁, hw₁⟩ := aux_sym_1661
    obtain ⟨w₂, hw₂⟩ := he''
    have h_step_10906 : (Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base w₁)} : Set ↥(S.aux_sym_217 i)) := by
      rw [h_step_47221 w₂, h_step_47221 w₁, hw₁, hw₂]
      exact aux_sym_2720
    have h_step_23023 := IsOpenMap.aux_mem_lem_1534 h_step_13034 h_step_18950 h_step_10906
    have h_step_18740 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_step_23023).map h_step_42416)
    rw [h_step_29402 w₂, h_step_29402 w₁] at h_step_18740
    have h_step_51930 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_step_18740).map h_step_2430)
    rw [hw₁, hw₂] at h_step_51930
    exact h_step_51930
  have h_step_31113 : (S.auxDef_9120 i).base x ∈ closure ({ξ} : Set ↥(S.schemeDef_270 i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x)
      ∈ closure ({(S.auxDef_6486 i).base ξ} : Set ↥(S.aux_sym_217 i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h_step_31113).map h_step_31363)
  have h_step_19607 : (S.auxDef_6486 i).base ξ ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
    obtain ⟨t, htc, aux_sym_1270⟩ := (mem_closure_iff.mp h1)
      (((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))ᶜ)
      ((S.sheafDef_18 i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at aux_sym_1270
    rwa [aux_sym_1270] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.auxDef_6486 i).base ξ) h_step_19607
  have h_step_11773 : c' ∈ ⇑(S.aux_sym_771 i).base ⁻¹'
      (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
        ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) := by
    have h5 : (S.aux_sym_771 i).base c' ∈ (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
        ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) := by
      rw [hc']
      refine ⟨?_, h_step_19607⟩
      rw [← h_step_31343]
      exact Set.mem_range_self ξ
    exact h5
  have h_step_38360 : c' ∈ Set.range ⇑(S.auxDef_6486 (i + 1)).base := by
    rw [h_step_21002]
    exact subset_closure h_step_11773
  obtain ⟨z, hz⟩ := h_step_38360
  have hfz : (S.auxDef_9120 i).base z = ξ := by
    apply h_step_28236.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base x)
      ∈ closure ({(S.aux_sym_771 i).base c'} : Set ↥(S.aux_sym_217 i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have aux_sym_5024 := hK2 c' ((S.auxDef_6486 (i + 1)).base x) (by rw [hc']; exact h_step_19607)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at aux_sym_5024
  exact h_step_34652.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr aux_sym_5024)

abbrev auxDef_5111 (i : ℕ) : (S.schemeDef_270 (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.auxDef_9120 i).base).obj (S.auxDef_6343 i)

theorem aux_iff_lem_1875 (i : ℕ) (x : ↥(S.schemeDef_270 (i + 1))) :
    x ∈ S.auxDef_5111 i ↔
      (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x) ∉
        ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := Iff.rfl

theorem aux_mem_lem_1344 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (i : ℕ) (hi : i < S.aux_sym_272)
    (C : Set ↥(S.schemeDef_270 (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.schemeDef_270 (i + 1)))
    (η : ↥(S.schemeDef_270 (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.schemeDef_270 i), C' ∈ irreducibleComponents ↥(S.schemeDef_270 i) ∧
      IsGenericPoint ((S.auxDef_9120 i).base η) C' ∧ C' ∉ S.auxDef_7070 i := by
  classical
  have h_step_44853 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 (i + 1)) :=
    S.aux_sym_4934 hN (i + 1) hi
  have h_step_3148 : CategoryTheory.IsIso (S.aux_sym_771 i ∣_ S.auxDef_6904 i) :=
    S.aux_lem_11261 i hi
  have h_step_31363 : Continuous ⇑(S.auxDef_6486 i).base := (S.auxDef_6486 i).base.hom.continuous
  have h_step_31899 : Continuous ⇑(S.auxDef_9120 i).base := (S.auxDef_9120 i).base.hom.continuous
  have h_step_2430 : Continuous ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base :=
    (Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base.hom.continuous
  have h_step_42416 : Continuous ⇑(CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base :=
    (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.schemeDef_270 (i + 1)),
      (S.auxDef_6486 i).base ((S.auxDef_9120 i).base x)
        = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base x) := by
    intro x
    have h2 : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base x
        = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base x := by
      rw [S.aux_eq_lem_12530 i]
    exact h2
  have h_step_31343 : Set.range ⇑(S.auxDef_6486 i).base
      = ((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_step_21002 : Set.range ⇑(S.auxDef_6486 (i + 1)).base
      = closure (⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))) :=
    S.aux_lem_22613 hN i hi
  have h_step_34652 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 (i + 1)).base :=
    S.aux_sym_7417 (i + 1)
  have h_step_28236 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base := S.aux_sym_7417 i
  have h_step_11437 : Set.range ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base
      = ((S.auxDef_6904 i : (S.aux_sym_217 i).Opens) : Set ↥(S.aux_sym_217 i)) := by
    rw [Scheme.Opens.range_ι]
  have h_step_29456 : Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base
      = ((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i : (S.aux_sym_217 (i + 1)).Opens) :
          Set ↥(S.aux_sym_217 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_step_18950 : Function.Injective ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base :=
    (Scheme.Opens.ι (S.auxDef_6904 i)).isEmbedding.injective
  have h_step_13034 : IsOpenMap ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base := by
    refine (Scheme.Opens.ι (S.auxDef_6904 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_step_11437]
    exact (S.auxDef_6904 i).2
  have h_step_47221 : ∀ x : ↥((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i).toScheme),
      (Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base x)
        = (S.aux_sym_771 i).base
          ((Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base x) := by
    intro x
    have h2 : ((S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
          Scheme.Opens.ι (S.auxDef_6904 i)).base x
        = (Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i) ≫ S.aux_sym_771 i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have h_step_50785 : ∀ y : ↥((S.auxDef_6904 i).toScheme),
      (S.aux_sym_771 i ∣_ S.auxDef_6904 i).base
          ((CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
        (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_step_29402 : ∀ x : ↥((S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i).toScheme),
      (CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base x) = x := by
    intro x
    have h2 : ((S.aux_sym_771 i ∣_ S.auxDef_6904 i) ≫
        CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.aux_sym_217 i),
      c ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      ∃ c' : ↥(S.aux_sym_217 (i + 1)), (S.aux_sym_771 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.auxDef_6904 i)).base := by
      rw [h_step_11437]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base
      ((CategoryTheory.inv (S.aux_sym_771 i ∣_ S.auxDef_6904 i)).base y), ?_⟩
    rw [← h_step_47221, h_step_50785, hy]
  have hK2 : ∀ c' e' : ↥(S.aux_sym_217 (i + 1)),
      (S.aux_sym_771 i).base c' ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      (S.aux_sym_771 i).base e' ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) →
      (S.aux_sym_771 i).base e'
          ∈ closure ({(S.aux_sym_771 i).base c'} : Set ↥(S.aux_sym_217 i)) →
      e' ∈ closure ({c'} : Set ↥(S.aux_sym_217 (i + 1))) := by
    intro c' e' hc' aux_sym_7719 aux_sym_2720
    have aux_sym_1661 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base := by
      rw [h_step_29456]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.aux_sym_771 i ⁻¹ᵁ S.auxDef_6904 i)).base := by
      rw [h_step_29456]
      exact aux_sym_7719
    obtain ⟨x, hx⟩ := aux_sym_1661
    obtain ⟨w, hw⟩ := he''
    have h_step_10906 : (Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.auxDef_6904 i)).base
          ((S.aux_sym_771 i ∣_ S.auxDef_6904 i).base x)} : Set ↥(S.aux_sym_217 i)) := by
      rw [h_step_47221 w, h_step_47221 x, hx, hw]
      exact aux_sym_2720
    have h_step_23023 := IsOpenMap.aux_mem_lem_1534 h_step_13034 h_step_18950 h_step_10906
    have h_step_18740 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_step_23023).map h_step_42416)
    rw [h_step_29402 w, h_step_29402 x] at h_step_18740
    have h_step_51930 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_step_18740).map h_step_2430)
    rw [hx, hw] at h_step_51930
    exact h_step_51930
  have h_step_33703 : (⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))))
      ⊆ ⇑(S.auxDef_6486 (i + 1)).base ''
        (↑(S.auxDef_5111 i) : Set ↥(S.schemeDef_270 (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.auxDef_6486 (i + 1)).base := by
      rw [h_step_21002]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.aux_iff_lem_1875 i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have h_step_56100 : Dense (↑(S.auxDef_5111 i) : Set ↥(S.schemeDef_270 (i + 1))) := by
    intro x
    have h2 := closure_mono h_step_33703
    rw [← h_step_21002] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [h_step_34652.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [h_step_34652.injective hyx] at hy
  have h_step_569 : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base η)
      ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
    obtain ⟨y, h_step_32025, hyV⟩ :=
      aux_nonempty_lem_103 h_step_56100 hC
    have hyc : y ∈ closure ({η} : Set ↥(S.schemeDef_270 (i + 1))) := by
      rw [hη]
      exact h_step_32025
    obtain ⟨z, hzV, h_step_4295⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.auxDef_5111 i) : Set ↥(S.schemeDef_270 (i + 1)))
        (S.auxDef_5111 i).2 hyV
    rw [Set.mem_singleton_iff] at h_step_4295
    rw [h_step_4295] at hzV
    exact (S.aux_iff_lem_1875 i η).mp hzV
  have aux_sym_6735 : ∀ ξ : ↥(S.schemeDef_270 i),
      (S.auxDef_9120 i).base η ∈ closure ({ξ} : Set ↥(S.schemeDef_270 i)) →
      ∃ z : ↥(S.schemeDef_270 (i + 1)), (S.auxDef_9120 i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.schemeDef_270 (i + 1))) := by
    intro ξ hmem
    have h1 : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base η)
        ∈ closure ({(S.auxDef_6486 i).base ξ} : Set ↥(S.aux_sym_217 i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map h_step_31363)
    have h_step_19607 : (S.auxDef_6486 i).base ξ ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
      obtain ⟨t, htc, aux_sym_1270⟩ := (mem_closure_iff.mp h1)
        (((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))ᶜ)
        ((S.sheafDef_18 i).support.2).isOpen_compl h_step_569
      rw [Set.mem_singleton_iff] at aux_sym_1270
      rwa [aux_sym_1270] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.auxDef_6486 i).base ξ) h_step_19607
    have h_step_11773 : c' ∈ ⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) := by
      have h5 : (S.aux_sym_771 i).base c' ∈ (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) := by
        rw [hc']
        refine ⟨?_, h_step_19607⟩
        rw [← h_step_31343]
        exact Set.mem_range_self ξ
      exact h5
    have h_step_38360 : c' ∈ Set.range ⇑(S.auxDef_6486 (i + 1)).base := by
      rw [h_step_21002]
      exact subset_closure h_step_11773
    obtain ⟨z, hz⟩ := h_step_38360
    have hfz : (S.auxDef_9120 i).base z = ξ := by
      apply h_step_28236.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base η)
        ∈ closure ({(S.aux_sym_771 i).base c'} : Set ↥(S.aux_sym_217 i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have aux_sym_5024 := hK2 c' ((S.auxDef_6486 (i + 1)).base η) (by rw [hc']; exact h_step_19607)
      (by rw [← hcomm η]; exact h_step_569) hspec
    rw [← hz] at aux_sym_5024
    exact specializes_iff_mem_closure.mp
      (h_step_34652.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr aux_sym_5024))
  have h_step_55644 : closure ({(S.auxDef_9120 i).base η} : Set ↥(S.schemeDef_270 i))
      ∈ irreducibleComponents ↥(S.schemeDef_270 i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have h_step_12211 : (S.auxDef_9120 i).base η ∈ closure ({ξ} : Set ↥(S.schemeDef_270 i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, h_step_41816⟩ := aux_sym_6735 ξ h_step_12211
    have h_step_30659 : C ⊆ closure ({z} : Set ↥(S.schemeDef_270 (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_41816) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.schemeDef_270 (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure h_step_30659
    have h_step_4295 : z ∈ closure ({η} : Set ↥(S.schemeDef_270 (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have h_step_15498 : ξ ∈ closure ({(S.auxDef_9120 i).base η} : Set ↥(S.schemeDef_270 i)) := by
      have aux_sym_5060 := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr h_step_4295).map h_step_31899)
      rwa [hfz] at aux_sym_5060
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.schemeDef_270 i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr h_step_15498) isClosed_closure hd'
  have h_step_18279 : closure ({(S.auxDef_9120 i).base η} : Set ↥(S.schemeDef_270 i))
      ∉ S.auxDef_7070 i := by
    intro hfr
    have h2 := ((S.aux_iff_lem_1941 i _).mp hfr).2
    exact h_step_569 (h2 ⟨(S.auxDef_9120 i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.auxDef_9120 i).base η} : Set ↥(S.schemeDef_270 i)), h_step_55644, rfl, h_step_18279⟩

def auxDef_7781 (j : ℕ) : (n : ℕ) → (S.aux_sym_217 (j + n) ⟶ S.aux_sym_217 j)
  | 0 => 𝟙 _
  | (n + 1) => S.aux_sym_771 (j + n) ≫ auxDef_7781 j n

@[simp] theorem aux_eq_lem_14815 (j : ℕ) : S.auxDef_7781 j 0 = 𝟙 _ := rfl

@[simp] theorem aux_eq_lem_8412 (j n : ℕ) :
    S.auxDef_7781 j (n + 1) = S.aux_sym_771 (j + n) ≫ S.auxDef_7781 j n := rfl

def auxDef_3844 (j : ℕ) : (n : ℕ) → (S.schemeDef_270 (j + n + 1) ⟶ S.schemeDef_270 j)
  | 0 => S.auxDef_9120 j
  | (n + 1) => S.auxDef_9120 (j + n + 1) ≫ auxDef_3844 j n

@[simp] theorem aux_eq_lem_7441 (j : ℕ) : S.auxDef_3844 j 0 = S.auxDef_9120 j := rfl

@[simp] theorem aux_eq_lem_6821 (j n : ℕ) :
    S.auxDef_3844 j (n + 1) = S.auxDef_9120 (j + n + 1) ≫ S.auxDef_3844 j n := rfl

private def auxDef_12145 (i j : ℕ) (f : S.aux_sym_217 i ⟶ S.aux_sym_217 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i), C ∉ S.auxDef_7070 i →
    ∀ η : ↥(S.schemeDef_270 i), IsGenericPoint η C →
      f.base ((S.auxDef_6486 i).base η) ∉ ((S.sheafDef_18 j).support : Set ↥(S.aux_sym_217 j))

private def auxDef_12578 (i j : ℕ) (f : S.aux_sym_217 i ⟶ S.aux_sym_217 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.schemeDef_270 i),
    ∀ η : ↥(S.schemeDef_270 i), IsGenericPoint η C →
      f.base ((S.auxDef_6486 i).base η) ∉ ((S.sheafDef_18 j).support : Set ↥(S.aux_sym_217 j))

private theorem aux_lem_29355 (i j : ℕ)
    (f : S.aux_sym_217 i ⟶ S.aux_sym_217 j) (h : auxDef_12578 S i j f) :
    auxDef_12145 S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem aux_lem_19367 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 l)) (i j : ℕ) (hi : i < S.aux_sym_272)
    (f : S.aux_sym_217 i ⟶ S.aux_sym_217 j) (hf : auxDef_12145 S i j f) :
    auxDef_12578 S (i + 1) j (S.aux_sym_771 i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.aux_mem_lem_1344 hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.auxDef_9120 i).base η) hgen
  have aux_sym_6233 : (S.auxDef_6486 i).base ((S.auxDef_9120 i).base η)
      = (S.aux_sym_771 i).base ((S.auxDef_6486 (i + 1)).base η) := by
    have h2 : (S.auxDef_9120 i ≫ S.auxDef_6486 i).base η
        = (S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i).base η := by
      rw [S.aux_eq_lem_12530 i]
    exact h2
  rw [aux_sym_6233] at hnot
  exact hnot

theorem aux_lem_2834 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.aux_sym_272, AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.aux_sym_272) (C : Set ↥(S.schemeDef_270 (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.schemeDef_270 (j + n + 1)))
    (η : ↥(S.schemeDef_270 (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.auxDef_7781 j (n + 1)).base ((S.auxDef_6486 (j + n + 1)).base η) ∉
      ((S.sheafDef_18 j).support : Set ↥(S.aux_sym_217 j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.aux_sym_272 →
      auxDef_12578 S (j + m + 1) j (S.auxDef_7781 j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ h_step_565 aux_sym_6897
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.aux_mem_lem_1344 hN (j + 0) (by omega) C₀ hC₀ h_step_565 aux_sym_6897
      have hnot := S.aux_lem_14645 (j + 0) C' hC' hfr
        ((S.auxDef_9120 (j + 0)).base h_step_565) hgen
      have aux_sym_6233 : (S.auxDef_6486 (j + 0)).base ((S.auxDef_9120 (j + 0)).base h_step_565)
          = (S.aux_sym_771 (j + 0)).base ((S.auxDef_6486 (j + 0 + 1)).base h_step_565) := by
        have h2 : (S.auxDef_9120 (j + 0) ≫ S.auxDef_6486 (j + 0)).base h_step_565
            = (S.auxDef_6486 (j + 0 + 1) ≫ S.aux_sym_771 (j + 0)).base h_step_565 := by
          rw [S.aux_eq_lem_12530 (j + 0)]
        exact h2
      rw [S.aux_eq_lem_8412 j 0, S.aux_eq_lem_14815, Category.comp_id, ← aux_sym_6233]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : auxDef_12145 S (j + (p + 1)) j (S.auxDef_7781 j (p + 1)) :=
        aux_lem_29355 S (j + p + 1) j
          (S.auxDef_7781 j (p + 1)) (ih (by omega))
      exact aux_lem_19367 S hN (j + (p + 1)) j (by omega)
        (S.auxDef_7781 j (p + 1)) hw
  exact key n hjn C hC η hη

end AuxNs3914

end AuxNs6572

end
