import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafSubmodule3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafSubmoduleMem5
import Reductions.Scheme.SchemeSheafList6

open AlgebraicGeometry CategoryTheory

universe u

namespace AuxNs6572

variable {X Y : Scheme.{u}}

private theorem comap_prod_eq_of_sheaf_lem {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.aux_sym_10190, ih]

theorem comap_eq_of_sheaf_lem_18 (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem sheaf_comap_mem_of_list_lem_3 (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hy
  obtain ⟨D, hD, h_step_27721⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr h_step_27721

theorem AuxNs6090.aux_sym_254 {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : AuxNs6090 E M) (h : Y ⟶ X) :
    AuxNs6090 (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have h_step_29053 : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have h_step_12338 : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, ← comap_eq_of_sheaf_lem_18 h (E.get i) U]
  have aux_sym_8200 : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => h_step_12338 i)
  rw [comap_eq_of_sheaf_lem_18 h M U, ha, comap_prod_eq_of_sheaf_lem, aux_sym_8200,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [h_step_29053 i]

theorem sheaf_comap_mem_of_list_lem_2 (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC h_step_30178 h_step_20122 h_step_12645
  obtain ⟨D, hD, h_step_3639⟩ := List.mem_map.mp hD'
  have h_step_39735 : D' = D.comap h := h_step_3639.symm
  subst h_step_39735
  have h_step_36440 : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact h_step_20122 (closure C) hC.closure
      (closure_minimal h_step_30178 (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_step_36440
  have h_step_19889 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp (h_step_30178 h_step_19889)
  have h_step_14239 : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp (h_step_12645 h_step_19889)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr h_step_14239) N.support.isClosed)
  intro C'' hC'' h_step_50531 hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have h_step_37539 : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have h_step_15859 : η ∈ (D.support : Set X) :=
    closure_minimal h_step_50531 D.support.isClosed h_step_37539
  have h_step_47693 : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨aux_sym_444, h_step_10722, h_step_32254⟩ := hg h_step_47693
  have h_step_13159 : h.base aux_sym_444 = η := h_step_32254
  have h_step_50581 : aux_sym_444 ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr ?_
    rw [h_step_13159]
    exact h_step_15859
  have h_step_38448 : closure ({aux_sym_444} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_step_50581) (D.comap h).support.isClosed
  have h_step_17022 : C ⊆ closure ({aux_sym_444} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_10722)) isClosed_closure
  have h_step_26588 : closure ({aux_sym_444} : Set Y) ⊆ C :=
    h_step_20122 (closure ({aux_sym_444} : Set Y)) isIrreducible_singleton.closure h_step_38448 h_step_17022
  have h_step_10100 : aux_sym_444 ∈ C := h_step_26588 (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ aux_sym_444 := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact h_step_10100
  have h_step_54696 : h.base ξ ⤳ h.base aux_sym_444 := hspec.map h.continuous
  have h_step_48902 : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← h_step_13159]
    exact specializes_iff_mem_closure.mp h_step_54696
  intro z hz
  have aux_sym_1439 : z ∈ closure C'' := subset_closure hz
  rw [← hη] at aux_sym_1439
  exact closure_minimal (Set.singleton_subset_iff.mpr h_step_48902) isClosed_closure aux_sym_1439

theorem sheaf_comap_of_list_lem_3 (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : AuxNs6137 E I M N) :
    AuxNs6137 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.aux_sym_10190]
  i_union_fld_2 := sheaf_comap_mem_of_list_lem_3 h E M hs.i_union_fld_2
  monomial := hs.monomial.aux_sym_254 h
  fld_2157 := sheaf_comap_mem_of_list_lem_2 h hg E N hs.fld_2157

theorem aux_lem_9731 (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem sheaf_comap_of_list_lem_2 (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : AuxNs6137 E I M N) :
    AuxNs6137 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  sheaf_comap_of_list_lem_3 h (aux_lem_9731 h) hs

theorem sheaf_comap_of_list_lem (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : AuxNs6137 E I M N) :
    AuxNs6137 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact sheaf_comap_of_list_lem_2 h hs

namespace AuxNs6137

theorem sheaf_comap_of_list_lem_4 {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : AuxNs6137 E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    AuxNs6137 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  sheaf_comap_of_list_lem h hs

end AuxNs6137

end AuxNs6572
