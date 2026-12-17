import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafSubset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListDefs6
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafListMem2
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Sheaf.SheafRingHomList
import Reductions.Scheme.SchemeSheafRingHom14
import Reductions.Scheme.SchemeSheafRingHom17
import Reductions.Scheme.SchemeSheafRingHom18
import Reductions.Scheme.SchemeSheafRingHom5
import Reductions.Scheme.SchemeSheafListEq22
import Reductions.Scheme.SchemeSheafComapEq14
import Reductions.Scheme.SchemeSheafListDefs3
import Reductions.Scheme.SchemeSheafListEq7
import Reductions.Scheme.SchemeSheafListLe2
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafListLe3
import Reductions.Scheme.SchemeSheafListEq10
import Reductions.Scheme.SchemeSheafIdeal24
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafRingHomDefs2
import Reductions.Scheme.SchemeSheafRingHomEq3
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafRingHom12
import Reductions.Scheme.SchemeSheafList15
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafComap8
import Reductions.Scheme.SchemeSheafComapEq12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem sheaf_le_lem : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ B : T.scheme.IdealSheafData, B * aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult = T.ideal := by
  intro T hV _ j hj
  obtain ⟨J, aux_sym_5952⟩ := sheaf_eq_lem T hV j hj
  refine ⟨J, ?_⟩
  rw [mul_comm]
  exact aux_sym_5952

private theorem aux_lem_22487 : schemeSheafComapDef_17.{u} := by
  delta schemeSheafComapDef_17
  exact fun T hT X' π Z hπ x' hx' A =>
    comap_eq_of_scheme_sheaf_lem_103 T hT Z X' π hπ x' hx' A

private theorem aux_lem_30104 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) :
    aux_sym_694.SchemeSheafListStruct4.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact scheme_sheaf_ne_lem
  · intro T hV Y q h inst hq m
    exact aux_sym_694.comap_eq_of_scheme_lem_20 T hV Y q h hq m
  · exact aux_sym_694.aux_sym_9626
  · exact aux_sym_694.aux_sym_10204
  · exact aux_sym_694.scheme_sheaf_lt_lem_4 sheaf_le_lem aux_sym_7963
  · exact aux_sym_694.scheme_sheaf_lt_lem_3 sheaf_le_lem
      aux_sym_7963
  · exact aux_sym_694.scheme_sheaf_lt_lem_2 h_step_46701

private theorem aux_lem_8695 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184) :
    SheafRingHomListStruct2.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hV K inst f E' m
    exact of_sheaf_ring_hom_lem_9 T hV K f E' m
  · exact ring_hom_lem_8
  · exact ring_hom_surjective_lem
  · exact sheaf_ring_hom_lt_lem h_step_46701 AuxNs6492.aux_lem_28706

private theorem aux_lem_28526 : aux_sym_694.SchemeSheafRingHomStruct3.{u} := by
  refine ⟨scheme_sheaf_eq_lem_16, sheaf_ring_hom_ne_lem, ?_, ?_, ?_, ?_, ?_⟩
  · intro T j hj K inst1 inst2 f E' h_step_34832 hD I₀ E₀ I₀' h_step_21666 hI hE
    obtain ⟨E'', e, hs, aux_sym_10045, h1, h2, h3, h4, h5, aux_sym_10106⟩ :=
      aux_sym_694.sheaf_list_exists_of_ring_hom_lem T j hj K f E' h_step_34832 hD I₀ E₀ I₀' h_step_21666 hI hE
    exact ⟨E'', e, hs, aux_sym_10045, h1.symm, h2, h3, h4, h5, aux_sym_10106⟩
  · intro T K inst1 inst2 f E'
    exact sheaf_ring_hom_lem T K f E'
  · intro T j hj K inst1 inst2 f E' h_step_31046 h_step_54454 h_step_34832
    exact aux_sym_694.list_comap_of_sheaf_lem_2 T j hj K f E' h_step_31046 h_step_54454 h_step_34832
  · intro T hV hO j hj K inst1 inst2 f E' h_step_31046 h_step_34832 h_step_54454 hV' hpre
    exact aux_sym_694.comap_of_sheaf_ring_hom_lem_2 sheaf_le_lem aux_sym_7963 T hV
      hO j hj K f E' h_step_31046.symm h_step_34832 h_step_54454 hV' hpre
  · intro T hV hO j hj K inst1 inst2 f E' h_step_31046 h_step_34832 h_step_54454 hV' hpre
    exact aux_sym_694.list_comap_of_sheaf_lem sheaf_le_lem aux_sym_7963 T hV hO
      j hj K f E' h_step_31046.symm h_step_34832 h_step_54454 hV' hpre

private theorem aux_lem_4679 : aux_sym_694.SchemeListComapStruct.{u} := by
  refine ⟨?_, ?_⟩
  · intro T hV hO j hj Y h htop
    exact aux_sym_694.comap_eq_of_scheme_sheaf_lem_96 sheaf_le_lem
      aux_sym_7963 T hV hO j hj Y h htop
  · intro T hV j hj Y h htop
    exact aux_sym_694.list_comap_of_scheme_lem_2 sheaf_le_lem
      aux_sym_7963 T hV j hj Y h htop

private theorem aux_lem_11751 (hres : AuxNs5746.{u}) :
    SchemeSheafComapStruct5 hres aux_lem_30184 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV j hj
    exact aux_sym_694.aux_lem_7305 T j hj
      (aux_sym_694.aux_lem_26147 T hV j hj)
  · intro T inst j hj s hpr aux_sym_1068
    exact aux_sym_694.scheme_comap_lem_11 hres aux_lem_30184 T j hj s hpr aux_sym_1068
  · intro T inst j hj hb s hpr aux_sym_1068
    exact aux_sym_694.scheme_comap_lem_4 hres aux_lem_30184 T j hj hb s hpr
      aux_sym_1068
  · intro T hV j hj S
    exact aux_sym_694.comap_lem_54 T hV j hj S
  · intro T inst j hj s hpr aux_sym_1068 t ht
    exact aux_sym_694.aux_subset_lem_128 hres aux_lem_30184 T j hj s hpr
      aux_sym_1068 t ht
  · intro T inst j hj hb s hpr aux_sym_1068 t ht
    exact aux_sym_694.aux_subset_lem_135 hres aux_lem_30184 T j hj hb s
      hpr aux_sym_1068 t ht
  · intro T hV
    exact aux_sym_694.aux_le_lem_4728 T hV
  · intro T hV h_step_39395 h_step_35767 j hj hpre aux_sym_8976 inst s hpr aux_sym_1068 t ht
    exact aux_sym_694.scheme_lem_101 hres aux_lem_30184 T hV
      h_step_39395 h_step_35767 j hj hpre aux_sym_8976 s hpr aux_sym_1068 t ht
  · intro T hV h_step_39395 h_step_35767 j hj aux_sym_8036 hb aux_sym_8976 inst s hpr aux_sym_1068 t ht
    exact aux_sym_694.scheme_le_lem_3 hres aux_lem_30184
      aux_lem_22487 T hV h_step_39395 j hj hb aux_sym_8976 s hpr aux_sym_1068
      (fun t _ => aux_sym_694.of_sheaf_list_lem_25 hres
        aux_lem_30184 T j hj (aux_sym_694.sheafComapDef T j hj)
        (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t) t ht
  · intro T inst j hj s hpr aux_sym_1068 t
    exact aux_sym_694.aux_lem_25633 hres aux_lem_30184 T j hj s hpr aux_sym_1068 t
  · intro T inst j hj hb s hpr aux_sym_1068 t
    exact aux_sym_694.aux_lem_5408 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068 t
  · intro X Y f inst I
    exact subset_of_scheme_lem_7 I.subschemeι f
  · intro T hV j hj
    exact aux_sym_694.aux_subset_lem_54 T j hj

private theorem aux_lem_21591 (hres : AuxNs5746.{u}) :
    AuxNs6865 hres aux_lem_30184 :=
  (aux_lem_3198 hres aux_lem_30184).aux_lem_501

theorem aux_lem_9757 (hres : AuxNs5746.{u}) :
    aux_sym_694.AuxNs5909 hres := by
  have h_step_20283 := aux_lem_21591 hres
  have h_step_46701 := h_step_20283.toAuxStruct299
  refine
    { fld_2097 := ?_
      baseChange := aux_lem_30104 hres h_step_46701
      fld_715 := ⟨fun X Y f hf => by have := hf; infer_instance⟩
      fld_186 := aux_lem_4679
      aux_sym_5400 := aux_lem_8695 hres h_step_46701
      aux_sym_7099 := aux_sym_694.aux_sym_7099
      fld_2539 := aux_lem_28526
      core := h_step_20283
      fld_205 := aux_lem_11751 hres }
  intro L j T hV hj Y q h inst hq E' hV' aux_sym_8036 hempty B' hB'
  exact SchemeSheafNs12.of_scheme_sheaf_lem_233 hres L j T hV hj Y q h hq E' hV'
    aux_sym_8036 hempty B' hB'

theorem aux_lem_4584 (hres : AuxNs5746.{u}) :
    SchemeSheafRingHomStruct2 hres aux_lem_30184 :=
  (aux_lem_9757 hres).toAuxStruct299

theorem aux_le_lem_7974 (hres : AuxNs5746.{u}) :
    ∀ (n : ℕ) (L O : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L O →
      ∀ (j : ℕ),
        AuxNs6162 (fun d => d ≤ n) j ((auxDef_8794 hres).auxDef_9332 L j) L :=
  aux_le_lem_10046 hres (aux_lem_9757 hres)

theorem aux_le_lem_9223 (hres : AuxNs5746.{u}) :
    ∀ (n : ℕ) (L O : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L O →
      AuxNs3821 (fun d => d ≤ n) fun j => (auxDef_8794 hres).auxDef_9332 L j :=
  aux_le_lem_6687 hres (aux_lem_9757 hres)

end AuxNs6572
