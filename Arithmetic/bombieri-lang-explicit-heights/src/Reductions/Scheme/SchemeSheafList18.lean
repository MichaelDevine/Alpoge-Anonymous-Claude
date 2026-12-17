import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheaf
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

private theorem of_scheme_lem_134 {X X' : Scheme.{u}} (φ : X' ⟶ X) (B' : AuxStruct71 X')
    (B : AuxStruct71 X) (h : AuxNs1146 φ B' B) :
    AuxNs1146 φ (AuxStruct155.auxDef_8343 B').auxDef_203 (AuxStruct155.auxDef_8343 B).auxDef_203 := by
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have h_step_22731 : (AuxStruct155.auxDef_8343 B').auxDef_203.length = B'.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_eq_lem_3588]
  have h_step_50404 : (AuxStruct155.auxDef_8343 B).auxDef_203.length = B.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_eq_lem_3588]
  refine ⟨by rw [h_step_22731, h_step_50404, hlen], fun i hi => σ i (hi.trans_eq h_step_22731), ?_, ?_, ?_⟩
  · simp only [AuxStruct155.aux_eq_lem_10791, AuxStruct155.aux_eq_lem_14280]
    exact h0
  · intro i hi
    simp only [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_8336]
    exact hpb i (hi.trans_eq h_step_22731)
  · intro i hi
    simp only [AuxStruct155.aux_eq_lem_7835, AuxStruct155.aux_eq_lem_15711]
    exact hc i (hi.trans_eq h_step_22731)

theorem AuxNs1146.aux_decl_829 {A B : AuxNs6492.{u}} (φ : A.scheme ⟶ B.scheme)
    (aux_sym_10768 : A.AuxNs274) (aux_sym_1795 : B.AuxNs274)
    (h : AuxNs1146 φ aux_sym_10768.toAuxStruct71 aux_sym_1795.toAuxStruct71) :
    AuxNs1146 φ (AuxNs3839.aux_decl_829 aux_sym_10768).toAuxStruct155.auxDef_203
      (AuxNs3839.aux_decl_829 aux_sym_1795).toAuxStruct155.auxDef_203 := by
  rw [AuxNs3839.aux_eq_lem_9281 aux_sym_10768,
    AuxNs3839.aux_eq_lem_9281 aux_sym_1795]
  exact of_scheme_lem_134 φ _ _ h

theorem AuxStruct155.eq_of_scheme_sheaf_lem_350 {X : Scheme.{u}} {Z Z' : X.IdealSheafData} (h_step_29256 : Z = Z')
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (hZ' : AuxNs5124 (𝟙 X) Z') (d : AuxStruct155 X) :
    (AuxStruct155.sheaf_aux Z aux_sym_5944 d).auxDef_203 = (AuxStruct155.sheaf_aux Z' hZ' d).auxDef_203 := by
  subst h_step_29256
  rfl

structure SchemeStruct2 : Prop where
  scheme_fld : ∀ (X Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.Smooth f →
    AlgebraicGeometry.Flat f

namespace aux_sym_694

structure SchemeSheafListStruct (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) : Prop where
  of_scheme_sheaf_lem_311 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      AuxNs1146
        (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
          (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
        (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (auxDef_12070 T j hj)).toAuxStruct71
  of_scheme_sheaf_lem_169 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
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
      (h_step_18783 : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832 =
        (schemeSheafDef_33 T j hj).comap h),
      AuxNs1146
        (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h (E'.get ⟨j, h_step_34832⟩)
          (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
        (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (auxDef_6088 T j hj)).toAuxStruct71

def auxDef_1140 (hres : AuxNs5746.{u}) (L : AuxNs588.{u}) (j : ℕ)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length) : Prop :=
  letI : AlgebraicGeometry.IsNoetherian T.scheme := aux_lem_10426 T hV
  (schemeSheafDef_33 T j hj = ⊤ ∧
      ∃ (hpr : (AuxNs3839.aux_decl_829 (L (auxDef_12070 T j hj))).schemeDef_140)
        (aux_sym_1068 : (sheafListDef_11 hres aux_lem_30184 T j hj (sheafComapDef_5 T)
            (sheafListComapDef_2 T) (L (auxDef_12070 T j hj)) hpr).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
        aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j =
          ((sheafListDef_11 hres aux_lem_30184 T j hj (sheafComapDef_5 T)
              (sheafListComapDef_2 T) (L (auxDef_12070 T j hj)) hpr).schemeSheafListDef_44
              T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183) ∨
    (schemeSheafDef_33 T j hj ≠ ⊤ ∧
      ∃ (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
        (hpr : (AuxNs3839.aux_decl_829 (L (auxDef_6088 T j hj))).schemeDef_140)
        (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres aux_lem_30184 T j hj (sheafComapDef T j hj)
              (sheafListComapDef_6 T j hj) (L (auxDef_6088 T j hj)) hpr)).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
        aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j =
          ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
              (sheafListDef_11 hres aux_lem_30184 T j hj (sheafComapDef T j hj)
                (sheafListComapDef_6 T j hj) (L (auxDef_6088 T j hj)) hpr)).schemeSheafListDef_44
              T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183)

theorem of_scheme_sheaf_lem_68 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : SchemeSheafListStruct4.{u}) (aux_sym_9274 : SchemeStruct2.{u}) (n : ℕ) (L : AuxNs588.{u})
    (j : ℕ) (aux_sym_8976 : SchemeSheafListStruct n L j)
    (h_step_19888 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h]
    (hq : h ≫ T.aux_sym_535 = q) (E' : List Y.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_1880 Y q h).boundary)
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs1146 h
      (((auxDef_8794 hres).auxDef_9332 L j
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := aux_lem_10426 T hV
  have : AlgebraicGeometry.IsNoetherian
      ((T.aux_sym_1880 Y q h).aux_sym_5079 E').scheme :=
    aux_lem_10426 _ hV'
  have : AlgebraicGeometry.IsNoetherian Y := aux_lem_10426 _ hV'
  have : AlgebraicGeometry.Flat h := aux_sym_9274.scheme_fld T.scheme Y h inferInstance
  rw [aux_lem_4901 hres L j ((T.aux_sym_1880 Y q h).aux_sym_5079 E'),
    aux_lem_4901 hres L j T]
  by_cases hcs : aux_sym_2398 T.ideal T.mult = ∅
  · have h_step_17750 : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [eq_of_scheme_sheaf_lem_356 hbc T hV Y q h hq E' T.mult, hcs] at hx
      exact hx
    rw [aux_eq_lem_8611 hres aux_lem_30184
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E') (fun S _ => L S) j h_step_34832 h_step_17750,
      aux_eq_lem_8611 hres aux_lem_30184 T
        (fun S _ => L S) j hj hcs]
    exact AuxNs1146.of_scheme_lem_524 h _ _ rfl rfl
  · have h_step_22841 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have h_step_32540 : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult).Nonempty := by
      obtain ⟨x, hx⟩ := h_step_22841
      obtain ⟨y, rfl⟩ := h.surjective x
      refine ⟨y, ?_⟩
      rw [eq_of_scheme_sheaf_lem_356 hbc T hV Y q h hq E' T.mult]
      exact hx
    have hpre : schemeSheafDef_33 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
        = (schemeSheafDef_33 T j hj).comap h :=
      hbc.fld_1419 T hV Y q h hq E' h_step_31046 j hj h_step_34832 h_step_54454 hV'
    have h_step_53037 := h_step_19888 T hV hj hdim hO h_step_35767 h_step_22841
    have h_step_16443 := h_step_19888 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' h_step_34832 h_step_302 h_step_27837 h_step_33038 h_step_32540
    unfold auxDef_1140 at h_step_53037 h_step_16443
    rcases h_step_53037 with ⟨aux_sym_5944, hpr, h_step_15528, aux_sym_5024⟩ | ⟨aux_sym_5944, hb, hpr, h_step_15528, aux_sym_5024⟩
    · rcases h_step_16443 with ⟨hZ', h_step_40243, h_step_25587, h_step_8220⟩ | ⟨hZ', h_step_11846, h_step_2629, h_step_25587, h_step_22193⟩
      · rw [aux_sym_5024, h_step_8220, AuxStruct155.aux_eq_lem_1208,
          AuxStruct155.aux_eq_lem_1208]
        exact h_step_46701.scheme_fld_6 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
          (schemeSheafListDef_3 T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h (E'.get ⟨j, h_step_34832⟩)
            (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
          ((of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) Y h
            (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)).flip)
          (AuxNs3839.aux_decl_829 (L (auxDef_12070 T j hj))).toAuxStruct155
          (AuxNs3839.aux_decl_829
            (L (auxDef_12070 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
          hpr h_step_40243
          (AuxNs1146.aux_decl_829 _ _ _
            (aux_sym_8976.of_scheme_sheaf_lem_311 T hV hdim hO h_step_35767 hj h_step_22841 Y q h hq E' h_step_31046 h_step_54454
              hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 h_step_32540 aux_sym_5944 hZ'))
      · exfalso
        have htc : (schemeSheafDef_33 T j hj).comap h = ⊤ := by
          rw [aux_sym_5944]
          simp
        exact hZ' (hpre.trans htc)
    · rcases h_step_16443 with ⟨hZ', h_step_2629, h_step_25587, h_step_22193⟩ | ⟨h_step_18783, hb', h_step_40243, h_step_25587, h_step_8220⟩
      · have hcontra : (schemeSheafDef_33 T j hj).comap h = ⊤ := by rw [← hpre]; exact hZ'
        exact absurd hcontra (comap_ne_of_scheme_sheaf_lem_3 hbc                  h (schemeSheafDef_33 T j hj) aux_sym_5944)
      · rw [aux_sym_5024, h_step_8220, AuxStruct155.aux_eq_lem_1208,
          AuxStruct155.aux_eq_lem_1208]
        have h_step_30975 : AuxNs5124 (𝟙 Y) ((schemeSheafDef_33 T j hj).comap h) :=
          comap_of_scheme_sheaf_lem_85 hres h_step_46701 j T Y q h E' hV' hj h_step_34832 hpre
        have h_step_43278 := h_step_46701.scheme_fld_6 _ _ _ _
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι h
          (schemeSheafListDef_3 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
            (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454))
          ((of_scheme_sheaf_lem_107 hbc T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) Y h
            (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_scheme_sheaf_lem_21 T j hj Y q h E' h_step_34832 h_step_54454)).flip)
          (AuxNs3839.aux_decl_829 (L (auxDef_6088 T j hj))).toAuxStruct155
          (AuxNs3839.aux_decl_829
            (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
          hpr h_step_40243
          (AuxNs1146.aux_decl_829 _ _ _
            (aux_sym_8976.of_scheme_sheaf_lem_169 T hV hdim hO h_step_35767 hj h_step_22841 Y q h hq E' h_step_31046 h_step_54454
              hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 h_step_32540 aux_sym_5944 hpre))
        have key := h_step_43278.sheaf_aux (schemeSheafDef_33 T j hj) hb h_step_30975
        rw [AuxStruct155.eq_of_scheme_sheaf_lem_350 hpre hb' h_step_30975
          (sheafListDef_11 hres aux_lem_30184
            ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832
            (sheafComapDef ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
            (sheafListComapDef_6 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)
            (L (auxDef_6088 ((T.aux_sym_1880 Y q h).aux_sym_5079 E') j h_step_34832)) h_step_40243)]
        exact key

end aux_sym_694

end AuxNs6572

end
