import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationEq3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafList14
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeMod19
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafRingHom
import Reductions.Scheme.SchemeSheafListEq18
import Reductions.Scheme.SchemeSheafRingHom5
import Reductions.Scheme.SchemeSheafComapEq11
import Reductions.Scheme.SchemeSheafListLe3
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafRingHomDefs2
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafComapLe4
import Reductions.Scheme.SchemeSheafList39
import Reductions.Scheme.SchemeSheafListIff
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafListEq24
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem aux_eq_lem_14398 (T : AuxNs6492.{u}) :
    aux_sym_694.sheafComapDef_5 T = T.ideal := by
  show T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal
  exact Scheme.IdealSheafData.comap_id _

private theorem aux_le_lem_4926 (T : AuxNs6492.{u}) (h_step_39395 : T.auxDef_7325) :
    ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) := h_step_39395

private theorem aux_lem_30989 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) :
    ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult := by
  intro _
  exact h_step_35767

private theorem aux_lem_23007 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_35767 : T.auxDef_9185 hV.fld_2769)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (h_step_18980 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140) :
    aux_sym_694.AuxNs871 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
      (aux_sym_694.sheafListComapDef_2 T) s hpr s.length := by
  have h_step_19948 : AuxNs2537 T.base T.aux_sym_535 (aux_sym_694.sheafComapDef_5 T) T.mult := by
    rw [aux_eq_lem_14398]
    exact h_step_35767
  have h_step_35869 : AuxNs918 T.aux_sym_535 (aux_sym_694.sheafListComapDef_2 T) := by
    rw [aux_sym_694.aux_eq_lem_6321]
    exact hV.aux_sym_2968
  have h_step_34832 : j < (aux_sym_694.sheafListComapDef_2 T).length := by
    rw [aux_sym_694.aux_eq_lem_6321]
    exact hj
  have h_step_29053 : (aux_sym_694.sheafListComapDef_2 T)[j]'h_step_34832 = T.boundary[j]'hj := by
    simp [aux_sym_694.aux_eq_lem_6321 T]
  have hlen : ((aux_sym_694.sheafListComapDef_2 T).eraseIdx j).length = T.boundary.length - 1 := by
    rw [aux_sym_694.aux_eq_lem_6321]
    simp [List.length_eraseIdx, hj]
  have h_step_49925 : List.take (T.boundary.length - 1) ((aux_sym_694.sheafListComapDef_2 T).eraseIdx j)
      = (aux_sym_694.sheafListComapDef_2 T).eraseIdx j := by
    rw [← hlen, List.take_length]
  exact aux_sym_694.of_sheaf_list_lem_22 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
    (aux_sym_694.sheafListComapDef_2 T) s hpr h_step_19948 hV.one_le_mult h_step_18980 hlift h_step_35869 h_step_34832 h_step_29053
    h_step_49925 s.length le_rfl

theorem aux_lem_3198 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) : AuxNs683 hres hno := by
  have hlift : schemeSheafListDef_18.{u} := scheme_sheaf_lem_15
  exact
    { fld_1028 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 h_step_18980 inst s hpr
        have := inst
        exact aux_sym_694.aux_lem_13588 hres hno hlift T hV
          (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 h_step_18980 s hpr
      fld_2722 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 hb h_step_18980 inst s hpr
        have := inst
        exact aux_sym_694.aux_lem_22074 hres hno hlift T hV
          (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 hb h_step_18980
          s hpr
          (aux_lem_3088 T hV j hj)
          (aux_sym_6935 T hV j hj)
          (aux_subset_lem_58 T hV j hj)
          (sheaf_eq_lem T hV j hj)
          (aux_sym_694.aux_lem_7305 T j hj
            (aux_sym_694.aux_lem_26147 T hV j hj))
      fld_1679 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944
        exact aux_sym_694.aux_lem_29083 T hV h_step_39395 h_step_35767 j hj aux_sym_5944
      fld_1084 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 h_step_18980 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact le_of_scheme_sheaf_lem_14 T.base T.aux_sym_535 T.ideal T.mult T.boundary
          (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr)
          (aux_sym_694.aux_lem_13588 hres hno hlift T hV
            (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 h_step_18980
            s hpr)
          (aux_le_lem_4926 T h_step_39395) i
          (by rw [aux_sym_694.eq_of_sheaf_list_lem_15]; exact hi) x
      fld_2032 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 hb h_step_18980 inst s hpr i hi x
        have := inst
        have := hV.charZero
        have := hV.smooth
        exact le_of_scheme_sheaf_lem_14 T.base T.aux_sym_535 T.ideal T.mult T.boundary
          (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr))
          (aux_sym_694.aux_lem_22074 hres hno hlift T hV
            (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 hb h_step_18980
            s hpr
            (aux_lem_3088 T hV j hj)
            (aux_sym_6935 T hV j hj)
            (aux_subset_lem_58 T hV j hj)
            (sheaf_eq_lem T hV j hj)
            (aux_sym_694.aux_lem_7305 T j hj
              (aux_sym_694.aux_lem_26147 T hV j hj)))
          (aux_le_lem_4926 T h_step_39395) i
          (by rw [AuxStruct155.aux_eq_lem_6169, aux_sym_694.eq_of_sheaf_list_lem_15]; exact hi) x
      aux_sym_8913 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 h_step_18980 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.fld_2769
        have h_step_10591 := aux_lem_23007 hres hno hlift T hV h_step_35767 j hj h_step_18980 s hpr
        exact aux_sym_694.aux_sym_8913 hres hno T j hj s hpr
          (fun i hi => h_step_10591.sheaf_comap_lt_of_list_lem i hi) hempty
      aux_sym_9831 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 hb h_step_18980 inst s hpr hempty
        have := inst
        have := hV.charZero
        have := hV.smooth
        have := hV.fld_2769
        obtain ⟨U₀, hU, hsupp, h_step_29153, hinv⟩ :=
          aux_sym_694.aux_le_lem_8641 hres hno hlift T hV
            (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 hb h_step_18980
            s hpr
            (aux_lem_3088 T hV j hj)
            (aux_sym_6935 T hV j hj)
            (aux_subset_lem_58 T hV j hj)
            (sheaf_eq_lem T hV j hj)
            (aux_sym_694.aux_lem_7305 T j hj
              (aux_sym_694.aux_lem_26147 T hV j hj))
        exact aux_sym_694.aux_sym_9831 hres hno T j hj hb s hpr
          (fun i hi => (hinv s.length le_rfl).sheaf_comap_lt_of_list_lem i hi)
          (aux_sym_694.comap_lem_50 hres hno T j hj hb s hpr) hempty
      scheme_fld_13 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact of_scheme_lem_147 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      scheme_fld_6 := by
        intro X Y S S' σ σ' φ ψ _ _ _ _ _ hsq d d' hc hc' hpb
        exact of_scheme_lem_408 hres hno σ σ' φ ψ hsq d d' hc hc' hpb
      fld_1864 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 h_step_18980 inst s hpr i hi
        have := inst
        exact aux_sym_694.comap_eq_lem_51 hres hno hlift T hV
          (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 h_step_18980
          s hpr i hi
      fld_1155 := by
        intro T hV h_step_39395 h_step_35767 j hj aux_sym_5944 hb h_step_18980 inst s hpr i hi
        have := inst
        exact aux_sym_694.comap_lem_42 hres hno hlift T hV
          (aux_le_lem_4926 T h_step_39395) (aux_lem_30989 T hV h_step_35767) j hj aux_sym_5944 hb h_step_18980
          s hpr
          (aux_lem_3088 T hV j hj)
          (aux_sym_6935 T hV j hj)
          (aux_subset_lem_58 T hV j hj)
          (sheaf_eq_lem T hV j hj)
          (aux_sym_694.aux_lem_7305 T j hj
            (aux_sym_694.aux_lem_26147 T hV j hj))
          i hi
      fld_2515 := by
        intro T hV L _ _ f hV' j hj hj'
        exact comap_of_ring_hom_lem_7 T hV L f hV' j hj hj'
      fld_1061 := by
        intro T hV Y q h _ hq hV' j hj hj'
        exact comap_of_scheme_lem T hV Y q h hq hV' j hj hj'
      aux_sym_7108 := by
        intro T hV j hj J hm aux_sym_8976 h_step_27571
        exact aux_sym_694.aux_sym_7108 T hV j hj J hm aux_sym_8976 h_step_27571 }

end AuxNs6572

end
