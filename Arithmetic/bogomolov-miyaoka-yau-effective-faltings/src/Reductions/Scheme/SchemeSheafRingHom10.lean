import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

noncomputable abbrev ringHomDef_27 (T : AuxNs6492.{u}) (K : Type u) [Field K]
    (f : T.base →+* K) :=
  CategoryTheory.Limits.pullback.fst T.aux_sym_535 (AuxNs6572.schemeRingHomDef_25 T.base K f)

theorem comap_eq_of_sheaf_ring_hom_lem (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData) (h_step_34832 : j < E'.length)
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary) :
    E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap (ringHomDef_27 T K f) := by
  have hj' : j < (T.aux_sym_125 K f).boundary.length := by
    have h := congrArg List.length h_step_54454
    simp only [List.length_take] at h
    omega
  have h1 : E'.get ⟨j, h_step_34832⟩ = (T.aux_sym_125 K f).boundary.get ⟨j, hj'⟩ :=
    eq_of_list_lem_44 E' (T.aux_sym_125 K f).boundary j h_step_54454 h_step_34832 hj'
  have key : ∀ (hh :
      j < (List.map (fun D => D.comap (ringHomDef_27 T K f)) T.boundary).length),
      (List.map (fun D => D.comap (ringHomDef_27 T K f)) T.boundary)[j]'hh
        = (T.boundary[j]'hj).comap (ringHomDef_27 T K f) := by
    intro hh
    simp
  exact h1.trans (key hj')

structure SheafRingHomListStruct2 : Prop where
  h_step_56107 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (K : Type u) [Field K] (f : T.base →+* K)
      (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData) (m : ℕ),
      aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal m =
        (ringHomDef_27 T K f) ⁻¹' aux_sym_2398 T.ideal m
  h_step_41826 :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (ringHomDef_27 T K f)
  surjective_proj :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (ringHomDef_27 T K f)
  h_step_33831 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (h_step_34832 : j < E'.length),
        List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary →
        ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91 →
        aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
          (aux_sym_694.schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f)

structure SheafRingHomListStruct (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) : Prop where
  of_scheme_sheaf_lem_311 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
      (h_step_31873 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
      (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
      (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
      (h_step_22228 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
      (h_step_31664 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
      (h_step_43939 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
      (h_step_34832 : j < E'.length)
      (h_step_55223 : (aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal T.mult).Nonempty)
      (h_step_49590 : aux_sym_694.schemeSheafDef_33 T j hj = ⊤)
      (h_step_18783 : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 = ⊤),
      AuxNs1146
        (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef_5 T)
          (aux_sym_694.sheafListComapDef_2 T) (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
          (E'.get ⟨j, h_step_34832⟩) (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
        (L (aux_sym_694.auxDef_12070 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (aux_sym_694.auxDef_12070 T j hj)).toAuxStruct71
  of_scheme_sheaf_lem_169 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
      (h_step_15923 : (aux_sym_2398 T.ideal T.mult).Nonempty) (K : Type u) [Field K] [CharZero K]
      (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
      (h_step_31873 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
      (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
      (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
      (h_step_22228 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
      (h_step_31664 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
      (h_step_43939 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
      (h_step_34832 : j < E'.length)
      (h_step_55223 : (aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal T.mult).Nonempty)
      (h_step_49590 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤)
      (h_step_18783 : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f)),
      AuxNs1146
        (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef T j hj)
          (aux_sym_694.sheafListComapDef_6 T j hj) (T.aux_sym_125 K f).scheme
          (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
          (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
        (L (aux_sym_694.auxDef_6088 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)).toAuxStruct71
        (L (aux_sym_694.auxDef_6088 T j hj)).toAuxStruct71

theorem of_sheaf_ring_hom_lem_10 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_10712 : SheafRingHomListStruct2.{u}) (n : ℕ)
    (L : AuxNs588.{u}) (j : ℕ) (aux_sym_8976 : SheafRingHomListStruct n L j)
    (h_step_55248 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      aux_sym_2398 T.ideal T.mult ≠ ∅ → aux_sym_694.auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs1146 (ringHomDef_27 T K f)
      (((auxDef_8794 hres).auxDef_9332 L j ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    aux_sym_694.aux_lem_10426 T hV
  have h_step_27244 : AlgebraicGeometry.IsNoetherian ((T.aux_sym_125 K f).aux_sym_5079 E').scheme :=
    aux_sym_694.aux_lem_10426 _ hV'
  have : AlgebraicGeometry.IsNoetherian (T.aux_sym_125 K f).scheme := h_step_27244
  have : AlgebraicGeometry.IsNoetherian
      (CategoryTheory.Limits.pullback T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) := h_step_27244
  have : AlgebraicGeometry.Flat (ringHomDef_27 T K f) := h_step_10712.h_step_41826 T K f
  have : AlgebraicGeometry.Flat
      (show (T.aux_sym_125 K f).scheme ⟶ T.scheme from ringHomDef_27 T K f) :=
    h_step_10712.h_step_41826 T K f
  have : AlgebraicGeometry.Flat
      (show ((T.aux_sym_125 K f).aux_sym_5079 E').scheme ⟶ T.scheme from
        ringHomDef_27 T K f) := h_step_10712.h_step_41826 T K f
  have h_step_9008 : AlgebraicGeometry.Surjective (ringHomDef_27 T K f) :=
    h_step_10712.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show (T.aux_sym_125 K f).scheme ⟶ T.scheme from ringHomDef_27 T K f) :=
    h_step_10712.surjective_proj T K f
  have : AlgebraicGeometry.Surjective
      (show ((T.aux_sym_125 K f).aux_sym_5079 E').scheme ⟶ T.scheme from
        ringHomDef_27 T K f) := h_step_10712.surjective_proj T K f
  have h_step_5457 : ((T.aux_sym_125 K f).aux_sym_5079 E').mult = T.mult := by
    rw [AuxNs6492.eq_of_sheaf_list_lem_26, AuxNs6492.eq_of_ring_hom_lem_217]
  have h_step_27934 : aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal T.mult =
      (ringHomDef_27 T K f) ⁻¹' aux_sym_2398 T.ideal T.mult :=
    h_step_10712.h_step_56107 T hV K f E' T.mult
  by_cases hcs : aux_sym_2398 T.ideal T.mult = ∅
  · have h_step_16942 : aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
        ((T.aux_sym_125 K f).aux_sym_5079 E').mult = ∅ := by
      rw [h_step_5457, h_step_27934, hcs]
      exact Set.preimage_empty
    exact AuxNs1146.of_scheme_lem_524 _ _ _
      (aux_eq_zero_lem_1209 hres n L j _ hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 h_step_16942)
      (aux_eq_zero_lem_1209 hres n L j T hV hdim hO h_step_35767 hj hcs)
  · have h_step_22841 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hcs
    have h_step_32540 : (aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal T.mult).Nonempty := by
      rw [h_step_27934]
      exact h_step_22841.preimage h_step_9008.surj
    have hcs' : aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
        ((T.aux_sym_125 K f).aux_sym_5079 E').mult ≠ ∅ := by
      rw [h_step_5457]
      exact Set.nonempty_iff_ne_empty.1 h_step_32540
    have hpre : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f) :=
      h_step_10712.h_step_33831 T hV K f E' h_step_31046 j hj h_step_34832 h_step_54454 hV'
    rw [aux_lem_4901 hres L j ((T.aux_sym_125 K f).aux_sym_5079 E'),
      aux_lem_4901 hres L j T]
    rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j T hV hj hO h_step_35767 hcs with
      ⟨aux_sym_5944, hpr, h_step_40862, heq⟩ | ⟨aux_sym_5944, hb, hpr, h_step_40862, heq⟩
    · have hZ' : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 = ⊤ := by
        rw [hpre, aux_sym_5944]
        simp
        rfl
      rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j ((T.aux_sym_125 K f).aux_sym_5079 E')
          hV' h_step_34832 h_step_27837 h_step_33038 hcs' with ⟨-, h_step_32855, h_step_22536, heq2⟩ | ⟨hZ2, -⟩
      · have h_step_45524 := aux_sym_8976.of_scheme_sheaf_lem_311 T hV hdim hO h_step_35767 hj h_step_22841 K f E' h_step_31046
          h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 h_step_32540 aux_sym_5944 hZ'
        have h_step_9972 := AuxNs1146.aux_decl_829
          (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) (T.aux_sym_125 K f).scheme
            (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
            (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
          (L (aux_sym_694.auxDef_12070 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832))
          (L (aux_sym_694.auxDef_12070 T j hj)) h_step_45524
        rw [heq h_step_40862, heq2 h_step_22536, AuxStruct155.aux_eq_lem_1208,
          AuxStruct155.aux_eq_lem_1208]
        exact h_step_46701.scheme_fld_6 T.scheme (T.aux_sym_125 K f).scheme
          (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_step_34832⟩).subscheme
          (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι
          (ringHomDef_27 T K f)
          (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) (T.aux_sym_125 K f).scheme
            (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
            (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
          ((aux_sym_694.of_scheme_sheaf_lem_107 hbc T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) (T.aux_sym_125 K f).scheme
            (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
            (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454)).flip)
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          (AuxNs3839.aux_decl_829
            (L (aux_sym_694.auxDef_12070 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832))).toAuxStruct155
          hpr h_step_32855 h_step_9972
      · exact absurd hZ' hZ2
    · have hZ' : aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 ≠ ⊤ := by
        rw [hpre]
        exact aux_sym_694.comap_ne_of_scheme_sheaf_lem_3 hbc (ringHomDef_27 T K f)
          (aux_sym_694.schemeSheafDef_33 T j hj) aux_sym_5944
      rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j ((T.aux_sym_125 K f).aux_sym_5079 E')
          hV' h_step_34832 h_step_27837 h_step_33038 hcs' with ⟨hZ2, -⟩ | ⟨-, hb2, h_step_32855, h_step_22536, heq2⟩
      · exact absurd hZ2 hZ'
      · have h_step_45524 := aux_sym_8976.of_scheme_sheaf_lem_169 T hV hdim hO h_step_35767 hj h_step_22841 K f E' h_step_31046
          h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 h_step_32540 aux_sym_5944 hpre
        have h_step_9972 := AuxNs1146.aux_decl_829
          (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef T j hj)
            (aux_sym_694.sheafListComapDef_6 T j hj) (T.aux_sym_125 K f).scheme
            (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
            (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
          (L (aux_sym_694.auxDef_6088 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832))
          (L (aux_sym_694.auxDef_6088 T j hj)) h_step_45524
        have key : AuxNs1146 (ringHomDef_27 T K f)
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184
              ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832
              (aux_sym_694.sheafComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
              (aux_sym_694.sheafListComapDef_6 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
              (L (aux_sym_694.auxDef_6088 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832))
              h_step_32855).auxDef_203
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
              (L (aux_sym_694.auxDef_6088 T j hj)) hpr).auxDef_203 :=
          h_step_46701.scheme_fld_6 T.scheme (T.aux_sym_125 K f).scheme
            (T.boundary.get ⟨j, hj⟩).subscheme (E'.get ⟨j, h_step_34832⟩).subscheme
            (T.boundary.get ⟨j, hj⟩).subschemeι (E'.get ⟨j, h_step_34832⟩).subschemeι
            (ringHomDef_27 T K f)
            (aux_sym_694.schemeSheafListDef_3 T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) (T.aux_sym_125 K f).scheme
              (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
              (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454))
            ((aux_sym_694.of_scheme_sheaf_lem_107 hbc T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
              (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f) (E'.get ⟨j, h_step_34832⟩)
              (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454)).flip)
            (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
            (AuxNs3839.aux_decl_829
              (L (aux_sym_694.auxDef_6088 ((T.aux_sym_125 K f).aux_sym_5079 E') j
                h_step_34832))).toAuxStruct155
            hpr h_step_32855 h_step_9972
        have hb2' : AuxNs5124 (𝟙 ((T.aux_sym_125 K f).aux_sym_5079 E').scheme)
            (aux_sym_694.schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832) := hb2
        rw [hpre] at hb2'
        rw [heq h_step_40862, heq2 h_step_22536, AuxStruct155.aux_eq_lem_1208,
          AuxStruct155.aux_eq_lem_1208,
          AuxStruct155.eq_of_scheme_sheaf_lem_350 hpre hb2 hb2'
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184
              ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832
              (aux_sym_694.sheafComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
              (aux_sym_694.sheafListComapDef_6 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
              (L (aux_sym_694.auxDef_6088 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)) h_step_32855)]
        exact key.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb hb2'

theorem of_scheme_sheaf_lem_284 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_10712 : SheafRingHomListStruct2.{u}) (n : ℕ)
    (L : AuxNs588.{u}) (j : ℕ) (aux_sym_8976 : SheafRingHomListStruct n L j)
    (h_step_19888 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      aux_sym_2398 T.ideal T.mult ≠ ∅ → aux_sym_694.auxDef_1140 hres L j T hV hj)
    (h_step_48516 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.dim ≤ n → T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 → j < T.boundary.length →
      ∀ i, i < ((auxDef_8794 hres).auxDef_9332 L j T).length →
        ((((auxDef_8794 hres).auxDef_9332 L j T).center i).support.carrier).Nonempty)
    (h_step_42024 : ∀ (Y : Scheme.{u}) (s : AuxStruct71 Y),
      (∀ i, i < s.length → s.center i ≠ ⊤) → s.aux_decl_619.AuxNs202 s)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs3978 (ringHomDef_27 T K f)
      (((auxDef_8794 hres).auxDef_9332 L j ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) := by
  have hstrict := of_sheaf_ring_hom_lem_10 hres h_step_46701 hbc h_step_10712 n L j aux_sym_8976 h_step_19888
    T hV hdim hO h_step_35767 hj K f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832
  refine hstrict.of_scheme_lem_252.aux_lem_132 ?_
  refine h_step_42024 _ _ ?_
  intro i hi
  exact (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mp
    (h_step_48516 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 i hi)

end AuxNs6572
