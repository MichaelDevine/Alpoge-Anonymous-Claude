import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1082
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealMem34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemesCurvesNs936

variable {X Y : Scheme.{u}}

private theorem prod_mem_of_ideal_lem_8 {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih]

theorem schemes_curves_dvd_of_ideal_lem (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem ideal_supp_mem_lem (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hy
  obtain ⟨D, hD, h_mem_hyp_2138⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr h_mem_hyp_2138

theorem SchemesCurvesTransportNs2.tensorLiouvilleDef_10 {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : SchemesCurvesTransportNs2 E M) (h : Y ⟶ X) :
    SchemesCurvesTransportNs2 (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have h_eq_hyp_5016 : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have h_abs_hyp_36 : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← schemes_curves_dvd_of_ideal_lem h (E.get i) U]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => h_abs_hyp_36 i)
  rw [schemes_curves_dvd_of_ideal_lem h M U, ha, prod_mem_of_ideal_lem_8, mvpoly_poly_tot_deg_le_lem_206,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [h_eq_hyp_5016 i]

theorem irred_supp_subset_of_ideal_lem (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC h_subset_hyp_152 h_step_hyp_22746 h_det_le_hyp
  obtain ⟨D, hD, h_eq_hyp_594⟩ := List.mem_map.mp hD'
  have h_step_hyp_45000 : D' = D.comap h := h_eq_hyp_594.symm
  subst h_step_hyp_45000
  have h_closed_hyp_86 : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact h_step_hyp_22746 (closure C) hC.closure
      (closure_minimal h_subset_hyp_152 (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_closed_hyp_86
  have h_mem_hyp_1594 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp (h_subset_hyp_152 h_mem_hyp_1594)
  have h_step_hyp_16150 : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp (h_det_le_hyp h_mem_hyp_1594)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr h_step_hyp_16150) N.support.isClosed)
  intro C'' hC'' h_step_hyp_57094 hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have h_mem_hyp_2888 : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have h_eq_hyp_2760 : η ∈ (D.support : Set X) :=
    closure_minimal h_step_hyp_57094 D.support.isClosed h_mem_hyp_2888
  have h_step_hyp_53876 : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨val_fld_48, h_step_hyp_12160, h_step_hyp_36548⟩ := hg h_step_hyp_53876
  have h_step_hyp_14912 : h.base val_fld_48 = η := h_step_hyp_36548
  have h_mem_hyp_3924 : val_fld_48 ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr ?_
    rw [h_step_hyp_14912]
    exact h_eq_hyp_2760
  have h_mem_hyp_2968 : closure ({val_fld_48} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_3924) (D.comap h).support.isClosed
  have h_subset_hyp_96 : C ⊆ closure ({val_fld_48} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h_step_hyp_12160)) isClosed_closure
  have h_card_le_hyp_212 : closure ({val_fld_48} : Set Y) ⊆ C :=
    h_step_hyp_22746 (closure ({val_fld_48} : Set Y)) isIrreducible_singleton.closure h_mem_hyp_2968 h_subset_hyp_96
  have h_mem_hyp_824 : val_fld_48 ∈ C := h_card_le_hyp_212 (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ val_fld_48 := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact h_mem_hyp_824
  have h_step_hyp_61804 : h.base ξ ⤳ h.base val_fld_48 := hspec.map h.continuous
  have h_mem_hyp_3824 : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← h_step_hyp_14912]
    exact specializes_iff_mem_closure.mp h_step_hyp_61804
  intro z hz
  have deriv_card_coeff_prop_lem : z ∈ closure C'' := subset_closure hz
  rw [← hη] at deriv_card_coeff_prop_lem
  exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_3824) isClosed_closure deriv_card_coeff_prop_lem

theorem ideal_eq_lem_390 (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs874 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  val_fld_3816 := ideal_supp_mem_lem h E M hs.val_fld_3816
  monomial := hs.monomial.tensorLiouvilleDef_10 h
  val_fld_4900 := irred_supp_subset_of_ideal_lem h hg E N hs.val_fld_4900

theorem schemes_curves_eq_lem_1180 (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem ideal_eq_lem_294 (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs874 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  ideal_eq_lem_390 h (schemes_curves_eq_lem_1180 h) hs

theorem ideal_eq_lem_170 (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : SchemesCurvesNs874 E I M N) :
    SchemesCurvesNs874 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact ideal_eq_lem_294 h hs

namespace SchemesCurvesNs874

theorem ideal_eq_lem_462 {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : SchemesCurvesNs874 E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    SchemesCurvesNs874 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  ideal_eq_lem_170 h hs

end SchemesCurvesNs874

end SchemesCurvesNs936
