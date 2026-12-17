import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafComap19
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

structure SchemeListComapStruct : Prop where
  comap_eq_of_scheme_sheaf_lem_96 :
    ∀ (T : AuxNs6492.{u}) (_hV : T.AuxNs91) (h_step_6639 : T.auxDef_7325) (j : ℕ)
      (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (schemeSheafDef_33 T j hj).comap h = ⊤ →
      (sheafComapDef T j hj).comap h = (sheafComapDef_5 T).comap h
  list_comap_of_scheme_lem_2 :
    ∀ (T : AuxNs6492.{u}) (_hV : T.AuxNs91) (j : ℕ) (hj : j < T.boundary.length)
      (Y : Scheme.{u}) (h : Y ⟶ T.scheme),
      (schemeSheafDef_33 T j hj).comap h = ⊤ →
      AuxNs6492.AuxNs1775
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j)))

structure SchemeSheafListStruct7 (hres : AuxNs5746.{u})
    (L : AuxNs588.{u}) (j : ℕ) : Prop where
  h_step_18434 :
    ∀ (T : AuxNs6492.{u}) (_hV : T.AuxNs91) (_hj : j < T.boundary.length) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
        (aux_sym_2398 T.ideal T.mult).Nonempty →
        aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ →
        ∀ (B' : AuxStruct71 Y), B'.length = 0 →
          AuxNs3978 h B' (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71)
  of_scheme_lem_282 :
    ∀ (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : AuxStruct71 X') (B : AuxStruct71 X),
      B'.length = 0 → B.length = 0 → AuxNs3978 φ B' B
  h_step_46995 :
    ∀ (A B : AuxNs6492.{u}) (φ : A.scheme ⟶ B.scheme) (aux_sym_10768 : A.AuxNs274) (aux_sym_1795 : B.AuxNs274),
      AuxNs3978 φ aux_sym_10768.toAuxStruct71 aux_sym_1795.toAuxStruct71 →
      AuxNs3978 φ (AuxNs3839.aux_decl_829 aux_sym_10768).toAuxStruct155.auxDef_203
        (AuxNs3839.aux_decl_829 aux_sym_1795).toAuxStruct155.auxDef_203

structure SchemeSheafListStruct5 (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) : Prop where
  h_step_34569 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
      (h_step_31873 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
      (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
      (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
      (h_step_22228 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
      (h_step_31664 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
      (h_step_43939 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
      (h_step_34832 : j < E'.length)
      (h_step_55223 : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty)
      (h_step_49590 : schemeSheafDef_33 T j hj ≠ ⊤)
      (h_step_50667 : (schemeSheafDef_33 T j hj).comap h = ⊤)
      (h_step_18783 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = ⊤),
      AuxNs3978
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
        (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (auxDef_6088 T j hj)).toAuxStruct71
  h_step_30795 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
      (h_step_31873 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
      (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
      (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
      (h_step_22228 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
      (h_step_31664 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
      (h_step_43939 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
      (h_step_34832 : j < E'.length)
      (h_step_55223 : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty)
      (h_step_49590 : schemeSheafDef_33 T j hj = ⊤)
      (h_step_18783 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 = ⊤),
      AuxNs3978
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
          (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
        (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (auxDef_12070 T j hj)).toAuxStruct71
  h_step_31643 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h]
      (_hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
      (h_step_31873 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
      (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
      (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
      (h_step_22228 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
      (h_step_31664 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
      (h_step_43939 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
      (h_step_34832 : j < E'.length)
      (h_step_55223 : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty)
      (h_step_49590 : schemeSheafDef_33 T j hj ≠ ⊤)
      (h_step_50667 : (schemeSheafDef_33 T j hj).comap h ≠ ⊤)
      (h_step_18783 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
        (schemeSheafDef_33 T j hj).comap h),
      AuxNs3978
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
          (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
        (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (auxDef_6088 T j hj)).toAuxStruct71

theorem of_scheme_sheaf_lem_55 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : SchemeSheafListStruct4.{u}) (aux_sym_9274 : SchemeStruct2.{u}) (n : ℕ) (L : AuxNs588.{u})
    (j : ℕ) (h_step_25383 : SchemeSheafListStruct7 hres L j)
    (aux_sym_8976 : SchemeSheafListStruct5 n L j)
    (h_step_19888 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs3978 h
      (((auxDef_8794 hres).auxDef_9332 L j
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) := by
  classical
  have h_step_5457 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult = T.mult := rfl
  by_cases hcs : (aux_sym_2398 T.ideal T.mult).Nonempty
  · by_cases hcs' : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty
    · have h_step_1431 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
          = (schemeSheafDef_33 T j hj).comap h :=
        hbc.fld_1419 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV'
      have h_step_40841 : AlgebraicGeometry.IsNoetherian T.scheme := aux_lem_10426 T hV
      have h_step_47404 : AlgebraicGeometry.IsNoetherian Y :=
        aux_lem_10426 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV'
      have h_step_11419 : AlgebraicGeometry.Flat h := aux_sym_9274.scheme_fld T.scheme Y h inferInstance
      rw [aux_lem_4901 hres L j T,
        aux_lem_4901 hres L j ((T.aux_sym_1880 Y q h).aux_sym_5079 E')]
      rcases h_step_19888 T hV hj hdim hO h_step_35767 hcs with ⟨aux_sym_5944, hpr, aux_sym_1068, heq⟩ | ⟨aux_sym_5944, hb, hpr, aux_sym_1068, heq⟩
      · rcases h_step_19888 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_34832 h_step_302 h_step_27837 h_step_33038 hcs' with
          ⟨hZ', h_step_40243, h_step_19234, heq'⟩ | ⟨hZ', hb', h_step_40243, h_step_19234, heq'⟩
        · rw [heq, heq', AuxStruct155.aux_eq_lem_1208,
            AuxStruct155.aux_eq_lem_1208]
          exact h_step_46701.scheme_fld_13 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_step_34832⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
            (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
              (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
            ((of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
              (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)).flip)
            (AuxNs3839.aux_decl_829 (L (auxDef_12070 T j hj))).toAuxStruct155
            (AuxNs3839.aux_decl_829
              (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
            hpr h_step_40243
            (h_step_25383.h_step_46995
              (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) (auxDef_12070 T j hj)
              (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
                (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
              (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))
              (L (auxDef_12070 T j hj))
              (aux_sym_8976.h_step_30795 T hV hdim hO h_step_35767 hj hcs Y q h hq E' h_step_31046 h_step_54454 hV'
                h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'))
        · refine absurd ?_ hZ'
          rw [h_step_1431, aux_sym_5944]
          exact AlgebraicGeometry.Scheme.IdealSheafData.comap_top ..
      · rcases h_step_19888 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_34832 h_step_302 h_step_27837 h_step_33038 hcs' with
          ⟨hZ', h_step_40243, h_step_19234, heq'⟩ | ⟨hZ', hb', h_step_40243, h_step_19234, heq'⟩
        · have htop : (schemeSheafDef_33 T j hj).comap h = ⊤ := h_step_1431.symm.trans hZ'
          rw [heq, heq', AuxStruct155.aux_eq_lem_1208,
            AuxStruct155.aux_eq_lem_1208]
          refine AuxNs3978.sheaf_comap_aux ?_ (schemeSheafDef_33 T j hj) hb htop
          exact h_step_46701.scheme_fld_13 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_step_34832⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
            (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
              (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
            ((of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
              Y h (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)).flip)
            (AuxNs3839.aux_decl_829 (L (auxDef_6088 T j hj))).toAuxStruct155
            (AuxNs3839.aux_decl_829
              (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
            hpr h_step_40243
            (h_step_25383.h_step_46995
              (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) (auxDef_6088 T j hj)
              (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
                (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
              (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))
              (L (auxDef_6088 T j hj))
              (aux_sym_8976.h_step_34569 T hV hdim hO h_step_35767 hj hcs Y q h hq E' h_step_31046 h_step_54454 hV'
                h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 htop hZ'))
        · have aux_sym_8036 : (schemeSheafDef_33 T j hj).comap h ≠ ⊤ := fun hcc => hZ' (h_step_1431.trans hcc)
          have h_step_51704 : AuxNs5124 (𝟙 Y) ((schemeSheafDef_33 T j hj).comap h) :=
            comap_of_scheme_sheaf_lem_85 hres h_step_46701 j T Y q h E' hV' hj h_step_34832 h_step_1431
          rw [heq, heq', AuxStruct155.aux_eq_lem_1208,
            AuxStruct155.aux_eq_lem_1208,
            AuxStruct155.eq_of_scheme_sheaf_lem_350 h_step_1431 hb' h_step_51704]
          refine AuxNs3978.sheaf_aux ?_ (schemeSheafDef_33 T j hj) hb h_step_51704 aux_sym_8036
          exact h_step_46701.scheme_fld_13 T.scheme Y
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_step_34832⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
            (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
              (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
            ((of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
              Y h (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)).flip)
            (AuxNs3839.aux_decl_829 (L (auxDef_6088 T j hj))).toAuxStruct155
            (AuxNs3839.aux_decl_829
              (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
            hpr h_step_40243
            (h_step_25383.h_step_46995
              (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832) (auxDef_6088 T j hj)
              (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
                (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
              (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))
              (L (auxDef_6088 T j hj))
              (aux_sym_8976.h_step_31643 T hV hdim hO h_step_35767 hj hcs Y q h hq E' h_step_31046 h_step_54454 hV'
                h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 aux_sym_8036 h_step_1431))
    · have hempty : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hcs'
      have hlen' : (((auxDef_8794 hres).auxDef_9332 L j
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71).length = 0 := by
        refine aux_eq_zero_lem_1209 hres n L j _ hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 ?_
        rw [h_step_5457]
        exact hempty
      exact h_step_25383.h_step_18434 T hV hj Y q h hq E' hV' hcs hempty _ hlen'
  · have hempty : aux_sym_2398 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    have h_step_38572 : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ := by
      rw [eq_of_scheme_sheaf_lem_356 hbc T hV Y q h hq E' T.mult, hempty]
      exact Set.preimage_empty
    have hlen : (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71).length = 0 :=
      aux_eq_zero_lem_1209 hres n L j T hV hdim hO h_step_35767 hj hempty
    have hlen' : (((auxDef_8794 hres).auxDef_9332 L j
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71).length = 0 := by
      refine aux_eq_zero_lem_1209 hres n L j _ hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 ?_
      rw [h_step_5457]
      exact h_step_38572
    exact h_step_25383.of_scheme_lem_282 T.scheme Y h _ _ hlen' hlen

end aux_sym_694

end AuxNs6572

end
