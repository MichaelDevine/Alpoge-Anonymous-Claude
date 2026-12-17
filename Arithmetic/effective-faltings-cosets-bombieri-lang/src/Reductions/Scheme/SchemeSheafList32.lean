import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafComapLe
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

abbrev auxDef_6590 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    T.AuxNs274 :=
  ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafListDef_44
      T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183

abbrev auxDef_1994 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    T.AuxNs274 :=
  ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
      T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183

end aux_sym_694

structure SchemeSheafComapStruct5 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) : Prop where
  h_step_55932 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme))
  scheme_comap_lem_11 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
          (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (aux_sym_694.auxDef_6590 hres hno T j hj s hpr aux_sym_1068).isoZero.hom
  scheme_comap_lem_4 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
      (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
          (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
            (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
            (aux_sym_694.sheafListComapDef_6 T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (aux_sym_694.auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).isoZero.hom).comap
          ((aux_sym_694.auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 0)
  h_step_40495 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.AuxNs274),
      schemeSheafDef_14 (S.schemeDef_142 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  aux_subset_lem_128 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
          (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.iUnionDef_4 t ⊆
          ⇑(aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr t) ⁻¹'
            ((aux_sym_694.auxDef_6590 hres hno T j hj s hpr aux_sym_1068).iUnionDef_6 j t)
  aux_subset_lem_135 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
      (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
          (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
            (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.iUnionDef_4 t ⊆
          ⇑(aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t) ⁻¹'
            ((aux_sym_694.auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).iUnionDef_6 j (t + 1))
  one_le_mult : ∀ T : AuxNs6492.{u}, T.AuxNs91 → 1 ≤ T.mult
  h_step_19530 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), aux_sym_694.schemeSheafDef_33 T j hj = ⊤ →
        (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
          (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
          (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
                T.aux_sym_535 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          schemeSheafDef_14 ((aux_sym_694.auxDef_6590 hres hno T j hj s hpr aux_sym_1068).schemeDef_142 t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                (aux_sym_694.sheafListComapDef_2 T) s hpr t))
  h_step_55612 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
      ∀ (j : ℕ) (hj : j < T.boundary.length), aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
        ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
        (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
          (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
          (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
              (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
                T.aux_sym_535 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          schemeSheafDef_14 ((aux_sym_694.auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).schemeDef_142 (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t))
  aux_lem_25633 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
          (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.schemeDef_142 t =
          aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr t ≫
            (aux_sym_694.auxDef_6590 hres hno T j hj s hpr aux_sym_1068).schemeDef_142 t
  aux_lem_5408 :
    ∀ (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
      (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
      (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
      (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
          (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
            (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
            T.aux_sym_535 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.schemeDef_142 t =
          aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t ≫
            (aux_sym_694.auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).schemeDef_142 (t + 1)
  h_step_54906 :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((schemeSheafDef_75 f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  h_step_43468 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def sheafComapDef_17 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.AuxNs274) : Prop :=
  ∃ (D : (t : ℕ) → (S.auxDef_136 t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, schemeSheafDef_14 (S.schemeDef_142 t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.auxDef_136 t)) ⊆ ((D t).support : Set ↥(S.auxDef_136 t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.auxDef_136 0)))) ∧
      D 1 = (D 0).comap (S.aux_sym_1013 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = schemeSheafDef_9 (S.aux_sym_1013 t) (S.center t) (D t)) ∧
    (aux_sym_2398 S.sheafDef_6 T.mult ∩ ((D S.length).support : Set ↥(S.auxDef_136 S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.iUnionDef_6 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        AuxNs3813 (D t).subscheme ((D t).subschemeι ≫ S.schemeDef_142 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.iUnionDef_6 j t)
          ((S.center t).comap (D t).subschemeι))

private theorem of_sheaf_comap_lem_2 {T : AuxNs6492.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.AuxNs274) (len : ℕ) (D : (t : ℕ) → (S.auxDef_136 t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, schemeSheafDef_14 (S.schemeDef_142 t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.auxDef_136 t)) ⊆ ((D t).support : Set ↥(S.auxDef_136 t)))
    (h5 : ∀ t < len, D (t + 1) = schemeSheafDef_9 (S.aux_sym_1013 t) (S.center t) (D t))
    (aux_sym_10106 : aux_sym_2398 (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.auxDef_136 len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.iUnionDef_6 j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        AuxNs3813 (D t).subscheme ((D t).subschemeι ≫ S.schemeDef_142 t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.iUnionDef_6 j t)
          ((S.center t).comap (D t).subschemeι)) :
    sheafComapDef_17 T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun h_step_51704 => Bool.noConfusion h_step_51704, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [AuxNs4161.aux_eq_lem_7390]
  exact aux_sym_10106

private theorem of_sheaf_comap_lem_3 {T : AuxNs6492.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.AuxNs274) (len : ℕ) (hlen : S.length = len + 1)
    (aux_sym_1531 : (S.auxDef_136 0).IdealSheafData) (aux_sym_4596 : (t : ℕ) → (S.auxDef_136 (t + 1)).IdealSheafData)
    (h_step_55372 : schemeSheafDef_14 (S.schemeDef_142 0) aux_sym_1531)
    (h1b : ∀ t ≤ len, schemeSheafDef_14 (S.schemeDef_142 (t + 1)) (aux_sym_4596 t))
    (h2 : aux_sym_1531 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.auxDef_136 0)) ⊆ (aux_sym_1531.support : Set ↥(S.auxDef_136 0)))
    (h_step_13057 : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.auxDef_136 (t + 1))) ⊆
        ((aux_sym_4596 t).support : Set ↥(S.auxDef_136 (t + 1))))
    (h4 : IsOpen (⇑aux_sym_1531.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.auxDef_136 0))))
    (h_step_6129 : aux_sym_4596 0 = aux_sym_1531.comap (S.aux_sym_1013 0))
    (h5 : ∀ t < len, aux_sym_4596 (t + 1) =
        schemeSheafDef_9 (S.aux_sym_1013 (t + 1)) (S.center (t + 1)) (aux_sym_4596 t))
    (aux_sym_10106 : aux_sym_2398 (S.ideal (len + 1)) T.mult ∩
             ((aux_sym_4596 len).support : Set ↥(S.auxDef_136 (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (aux_sym_4596 t).subscheme.IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥(aux_sym_4596 t).subscheme,
            (aux_sym_4596 t).subschemeι x ∉ S.iUnionDef_6 j (t + 1) →
              ∃ V : (aux_sym_4596 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (aux_sym_4596 t).subschemeι).comap V.ι) ∧
        AuxNs3813 (aux_sym_4596 t).subscheme ((aux_sym_4596 t).subschemeι ≫ S.schemeDef_142 (t + 1)) J T.mult
          (⇑(aux_sym_4596 t).subschemeι ⁻¹' S.iUnionDef_6 j (t + 1))
          ((S.center (t + 1)).comap (aux_sym_4596 t).subschemeι)) :
    sheafComapDef_17 T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.auxDef_136 t).IdealSheafData) aux_sym_1531
      (fun t' _ => aux_sym_4596 t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h_step_55372
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h_step_13057 t (by omega)
  · intro _
    refine ⟨?_, h4, h_step_6129⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [AuxNs4161.aux_eq_lem_7390, hlen]
    exact aux_sym_10106
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem comap_eq_of_scheme_sheaf_lem_82 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (schemeSheafDef_75 f I).comap f = I :=
  comap_eq_of_scheme_sheaf_lem_158 f I

private theorem comap_eq_of_scheme_sheaf_lem_176 {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : aux_sym_2398 I m = (∅ : Set ↥Y)) :
    aux_sym_2398 (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [comap_eq_of_scheme_sheaf_lem_22, h, Set.preimage_empty]

private theorem scheme_sheaf_mem_lem {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (aux_sym_861 : X ⟶ Spec (CommRingCat.of k)) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (h_step_12859 : Set ↥Y)
    (h_step_16250 ZY : Y.IdealSheafData)
    (hp : aux_sym_861 = f ≫ aux_sym_9633)
    (h_step_18265 : Mem ⊆ ⇑f ⁻¹' h_step_12859)
    (hIY : h_step_16250.comap f = I)
    (h_step_36932 : ZY = schemeSheafDef_75 f Z)
    (hnz : AuxNs2963 I)
    (h_step_35614 : AuxNs3813 X aux_sym_861 I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      AuxNs2963 J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ h_step_12859 →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (h_step_16250.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      AuxNs3813 (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ aux_sym_9633) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_step_12859)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ aux_sym_9633 =
      (schemeDef_78 f).hom ≫ aux_sym_861 := by
    rw [hp, ← Category.assoc, scheme_eq_lem_87]
  have aux_sym_8526 : I.comap (schemeDef_78 f).hom =
      h_step_16250.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← scheme_eq_lem_87 f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (schemeDef_78 f).hom,
    comap_of_scheme_sheaf_lem_44 (schemeDef_78 f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) aux_sym_8526
  · have h_step_28022 := AuxNs3813.comap_of_scheme_sheaf_lem_39 (schemeDef_78 f) hpe h_step_35614
    have hsub : ⇑(schemeDef_78 f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_step_12859 := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := h_step_18265 hx
      rw [Set.mem_preimage] at h2
      have aux_sym_989 : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(schemeDef_78 f).hom x) := by
        rw [← scheme_eq_lem_87 f]
        simp
      rw [Set.mem_preimage, aux_sym_989]
      exact h2
    have h_step_49927 : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (schemeDef_78 f).hom := by
      rw [h_step_36932, ← scheme_eq_lem_87 f, Scheme.IdealSheafData.comap_comp,
        comap_eq_of_scheme_sheaf_lem_82 f Z]
    rw [h_step_49927]
    exact of_scheme_sheaf_lem_148 hsub h_step_28022

private theorem of_comap_lem {T : AuxNs6492.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.AuxNs274) (hlen : S.length = 0)
    (aux_sym_4595 : schemeSheafDef_14 (S.schemeDef_142 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    sheafComapDef_17 T j hj S := by
  refine of_sheaf_comap_lem_2 j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.auxDef_136 t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact aux_sym_4595
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : aux_sym_2398 (S.ideal 0) T.mult = (∅ : Set ↥(S.auxDef_136 0)) := by
      rw [AuxNs4161.aux_sym_3230]
      exact comap_eq_of_scheme_sheaf_lem_176 S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem scheme_of_sheaf_list_lem_4 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (aux_sym_694.sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj I₀ E₀ s hpr
          (t + 1)) =
      schemeSheafDef_9
        ((aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj I₀ E₀ s hpr).map t)
        ((aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (AuxNs3839.aux_decl_829 s).toAuxStruct155.length := by
    rw [show (AuxNs3839.aux_decl_829 s).toAuxStruct155.length = s.length from
      AuxNs3839.aux_eq_lem_11218 s]
    exact ht
  exact of_scheme_lem_81 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres aux_lem_30184 hpr t hlt

private def schemeSheafDef_40 (hres : AuxNs5746.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).auxDef_136
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr t)

private theorem aux_lem_8792 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) :
    (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).length =
      s.length :=
  aux_sym_694.eq_of_sheaf_list_lem_15 hres aux_lem_30184 T j hj
    (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr

private theorem aux_le_lem_10262 (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : aux_sym_694.schemeSheafDef_33 T j hj = ⊤)
    (h_step_756 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      schemeSheafDef_14
        ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).schemeDef_142 t)
        (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t) :=
  h_step_19888.h_step_19530 T hV hO hD j hj htop h_step_756 s hpr aux_sym_1068

private theorem comap_lem_15 (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) :
    schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
          aux_sym_1068).isoZero.hom :=
  h_step_19888.scheme_comap_lem_11 T j hj s hpr aux_sym_1068

private theorem aux_lem_19724 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).center t =
      schemeSheafDef_75 (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr t)
        (s.center t) :=
  aux_sym_694.of_sheaf_list_lem_49 hres aux_lem_30184
    T j hj (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr t

private theorem aux_subset_lem_107 (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
          aux_sym_1068).center t).support :
        Set ↥((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
          aux_sym_1068).auxDef_136 t)) ⊆
      ((schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).support :
        Set ↥((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
          aux_sym_1068).auxDef_136 t)) := by
  have := aux_sym_694.of_sheaf_list_lem_9 hres
    aux_lem_30184 T j hj (aux_sym_694.sheafComapDef_5 T)
    (aux_sym_694.sheafListComapDef_2 T) s hpr t
  rw [aux_lem_19724 hres T j hj s hpr aux_sym_1068 t]
  exact h_step_19888.h_step_54906 _ _
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr t) (s.center t)

private theorem aux_lt_lem_278 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 (t + 1) =
        schemeSheafDef_9
          (((aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s
                hpr).schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary
              aux_sym_1068).auxDef_2183.aux_sym_1013 t)
          (((aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s
                hpr).schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary
              aux_sym_1068).auxDef_2183.center t)
          (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t) := by
  intro t ht
  rw [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_8556]
  exact scheme_of_sheaf_list_lem_4 hres T j hj (aux_sym_694.sheafComapDef_5 T)
    (aux_sym_694.sheafListComapDef_2 T) s hpr t ht

private theorem aux_eq_lem_2455
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : aux_sym_694.schemeSheafDef_33 T j hj = ⊤)
    (h_step_756 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary)
    (hfin : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    aux_sym_2398
        ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).ideal
          s.length) T.mult ∩
      ((schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 s.length).support :
        Set ↥((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
          aux_sym_1068).auxDef_136 s.length)) = ∅ :=
  h_step_46701.aux_sym_8913 T hV hO hD j hj htop h_step_756 s hpr hfin

private theorem sheaf_comap_lt_lem_3 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : aux_sym_694.schemeSheafDef_33 T j hj = ⊤)
    (h_step_756 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary)
    (h_step_35614 : ∀ t < s.length,
      AuxNs3813 (s.auxDef_136 t) (s.schemeDef_142 t) (s.ideal t) T.mult (s.iUnionDef_4 t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subscheme.IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥(schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subscheme,
            (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subschemeι x ∉
                (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
                  aux_sym_1068).iUnionDef_6 j t →
              ∃ V : (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
                      aux_sym_1068).ideal t).comap
                    (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subschemeι).comap V.ι) ∧
        AuxNs3813 (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subscheme
          ((schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subschemeι ≫
            (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
              aux_sym_1068).schemeDef_142 t) J T.mult
          (⇑(schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subschemeι ⁻¹'
            (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
              aux_sym_1068).iUnionDef_6 j t)
          (((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
            aux_sym_1068).center t).comap (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068 t).subschemeι) := by
  intro t ht
  have := aux_sym_694.of_sheaf_list_lem_9 hres
    aux_lem_30184 T j hj (aux_sym_694.sheafComapDef_5 T)
    (aux_sym_694.sheafListComapDef_2 T) s hpr t
  exact scheme_sheaf_mem_lem
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr t)
    (s.schemeDef_142 t)
    ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).schemeDef_142 t)
    (s.ideal t) (s.center t) T.mult (s.iUnionDef_4 t)
    ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr
      aux_sym_1068).iUnionDef_6 j t)
    ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).ideal t)
    ((aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068).center t)
    (h_step_19888.aux_lem_25633 T j hj s hpr aux_sym_1068 t)
    (h_step_19888.aux_subset_lem_128 T j hj s hpr aux_sym_1068 t ht)
    (h_step_46701.fld_1864 T hV hO hD j hj htop h_step_756 s hpr t (le_of_lt ht))
    (aux_lem_19724 hres T j hj s hpr aux_sym_1068 t)
    (AuxNs4161.aux_lem_5704 aux_lem_22218 h_step_756 s t (le_of_lt ht))
    (h_step_35614 t ht)

private theorem aux_lem_12137 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : aux_sym_694.schemeSheafDef_33 T j hj = ⊤)
    (h_step_756 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary)
    (h_step_35614 : ∀ t < s.length,
      AuxNs3813 (s.auxDef_136 t) (s.schemeDef_142 t) (s.ideal t) T.mult (s.iUnionDef_4 t) (s.center t))
    (hfin : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    sheafComapDef_17 T j hj
      (aux_sym_694.auxDef_6590 hres aux_lem_30184 T j hj s hpr aux_sym_1068) :=
  of_sheaf_comap_lem_2 j hj _ s.length (schemeSheafDef_40 hres T j hj s hpr aux_sym_1068)
    (aux_lem_8792 hres T j hj s hpr aux_sym_1068)
    (aux_le_lem_10262 hres h_step_19888 T hV hO hD j hj htop h_step_756 s hpr aux_sym_1068)
    (comap_lem_15 hres h_step_19888 T j hj s hpr aux_sym_1068)
    (fun t _ => aux_subset_lem_107 hres h_step_19888 T j hj s hpr aux_sym_1068 t)
    (aux_lt_lem_278 hres T j hj s hpr aux_sym_1068)
    (aux_eq_lem_2455 hres h_step_46701 T hV hO hD j hj htop h_step_756 s hpr aux_sym_1068 hfin)
    (sheaf_comap_lt_lem_3 hres h_step_46701 h_step_19888 T hV hO hD j hj htop h_step_756 s hpr aux_sym_1068 h_step_35614)

private def schemeSheafDef_35 (hres : AuxNs5746.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068).auxDef_136
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t)

private theorem aux_lem_33211 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (aux_sym_694.eq_of_sheaf_list_lem_15 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)

private theorem aux_lem_10873 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068).isoZero =
      Iso.refl T.scheme :=
  AuxStruct155.aux_eq_lem_14726 (aux_sym_694.schemeSheafDef_33 T j hj) hb
    (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)

private theorem aux_lem_28862 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068).center 0 =
      aux_sym_694.schemeSheafDef_33 T j hj :=
  AuxStruct155.aux_eq_lem_579 (aux_sym_694.schemeSheafDef_33 T j hj) hb
    (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)

private theorem comap_eq_lem_10 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (aux_lem_10873 hres T j hj hb s hpr aux_sym_1068)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem comap_subset_lem (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).center 0).support :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
            aux_sym_1068).isoZero.hom).support) :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 0)) := by
  rw [aux_lem_28862 hres T j hj hb s hpr aux_sym_1068,
    comap_eq_lem_10 hres T j hj hb s hpr aux_sym_1068]
  exact h_step_19888.h_step_43468 T hV j hj

private theorem comap_lem_39
    (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).isoZero.hom).subschemeι ⁻¹'
      ((((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).center 0).support) :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 0))) := by
  rw [aux_lem_28862 hres T j hj hb s hpr aux_sym_1068,
    comap_eq_lem_10 hres T j hj hb s hpr aux_sym_1068]
  exact h_step_19888.h_step_55932 T hV j hj

private theorem aux_lem_30666 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
        aux_sym_1068).center (t + 1) =
      schemeSheafDef_75 (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
        (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t)
        (s.center t) :=
  aux_sym_694.of_sheaf_list_lem_49 hres aux_lem_30184
    T j hj (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t

private theorem aux_subset_lem_168 (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).center (t + 1)).support :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 (t + 1))) ⊆
      ((schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).support :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 (t + 1))) := by
  have := aux_sym_694.of_sheaf_list_lem_9 hres
    aux_lem_30184 T j hj (aux_sym_694.sheafComapDef T j hj)
    (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t
  rw [aux_lem_30666 hres T j hj hb s hpr aux_sym_1068 t]
  exact h_step_19888.h_step_54906 _ _
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t)
    (s.center t)

private theorem scheme_lt_lem_4 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
            (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr
            (t + 1)) =
        schemeSheafDef_9
          ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
              (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).map (t + 1))
          ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
              (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr
              t)) := by
  intro t ht
  rw [AuxStruct155.aux_eq_lem_8395, AuxStruct155.aux_eq_lem_362]
  exact scheme_of_sheaf_list_lem_4 hres T j hj (aux_sym_694.sheafComapDef T j hj)
    (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t ht

private theorem aux_lt_lem_967 (hres : AuxNs5746.{u})
    (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 (t + 1) =
        schemeSheafDef_9
          (((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                  (aux_sym_694.sheafComapDef T j hj)
                  (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
              T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.aux_sym_1013 (t + 1))
          (((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                  (aux_sym_694.sheafComapDef T j hj)
                  (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafListDef_44
              T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.center (t + 1))
          (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t) := by
  intro t ht
  rw [AuxNs3839.aux_eq_lem_12104, AuxNs3839.aux_eq_lem_8556]
  exact scheme_lt_lem_4 hres T j hj hb s hpr t ht

private theorem aux_le_lem_8886 (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_8036 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (h_step_756 : (aux_sym_694.auxDef_6088 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      schemeSheafDef_14
        ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).schemeDef_142 (t + 1))
        (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t) :=
  h_step_19888.h_step_55612 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr aux_sym_1068

private theorem comap_lem (hres : AuxNs5746.{u})
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
            aux_sym_1068).isoZero.hom).comap
        ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).aux_sym_1013 0) :=
  h_step_19888.scheme_comap_lem_4 T j hj hb s hpr aux_sym_1068

private theorem aux_eq_lem_9162
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_8036 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (h_step_756 : (aux_sym_694.auxDef_6088 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hfin : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    aux_sym_2398
        ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).ideal (s.length + 1)) T.mult ∩
      ((schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 s.length).support :
        Set ↥((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
          aux_sym_1068).auxDef_136 (s.length + 1))) = ∅ :=
  h_step_46701.aux_sym_9831 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr hfin

private theorem sheaf_comap_lt_lem (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_8036 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (h_step_756 : (aux_sym_694.auxDef_6088 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary)
    (h_step_35614 : ∀ t < s.length,
      AuxNs3813 (s.auxDef_136 t) (s.schemeDef_142 t) (s.ideal t) T.mult (s.iUnionDef_4 t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subscheme.IdealSheafData,
        AuxNs2963 J ∧
        (∀ x : ↥(schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subscheme,
            (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subschemeι x ∉
                (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
                  aux_sym_1068).iUnionDef_6 j (t + 1) →
              ∃ V : (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
                      aux_sym_1068).ideal (t + 1)).comap
                    (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subschemeι).comap V.ι) ∧
        AuxNs3813 (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subscheme
          ((schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subschemeι ≫
            (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
              aux_sym_1068).schemeDef_142 (t + 1)) J T.mult
          (⇑(schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subschemeι ⁻¹'
            (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
              aux_sym_1068).iUnionDef_6 j (t + 1))
          (((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
            aux_sym_1068).center (t + 1)).comap
              (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068 t).subschemeι) := by
  intro t ht
  have := aux_sym_694.of_sheaf_list_lem_9 hres
    aux_lem_30184 T j hj (aux_sym_694.sheafComapDef T j hj)
    (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t
  exact scheme_sheaf_mem_lem
    (aux_sym_694.sheafListDef_3 hres aux_lem_30184 T j hj
      (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr t)
    (s.schemeDef_142 t)
    ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
      aux_sym_1068).schemeDef_142 (t + 1))
    (s.ideal t) (s.center t) T.mult (s.iUnionDef_4 t)
    ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
      aux_sym_1068).iUnionDef_6 j (t + 1))
    ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
      aux_sym_1068).ideal (t + 1))
    ((aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr
      aux_sym_1068).center (t + 1))
    (h_step_19888.aux_lem_5408 T j hj hb s hpr aux_sym_1068 t)
    (h_step_19888.aux_subset_lem_135 T j hj hb s hpr aux_sym_1068 t ht)
    (h_step_46701.fld_1155 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr t (le_of_lt ht))
    (aux_lem_30666 hres T j hj hb s hpr aux_sym_1068 t)
    (AuxNs4161.aux_lem_5704 aux_lem_22218 h_step_756 s t (le_of_lt ht))
    (h_step_35614 t ht)

private theorem aux_lem_25210 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (hO : T.auxDef_7325) (hD : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_8036 : aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj))
    (h_step_756 : (aux_sym_694.auxDef_6088 T j hj).AuxNs91)
    (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
        (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s
          hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary)
    (h_step_35614 : ∀ t < s.length,
      AuxNs3813 (s.auxDef_136 t) (s.schemeDef_142 t) (s.ideal t) T.mult (s.iUnionDef_4 t) (s.center t))
    (hfin : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    sheafComapDef_17 T j hj
      (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068) :=
  of_sheaf_comap_lem_3 j hj _ s.length (aux_lem_33211 hres T j hj hb s hpr aux_sym_1068)
    ((T.boundary.get ⟨j, hj⟩).comap
      (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068).isoZero.hom)
    (schemeSheafDef_35 hres T j hj hb s hpr aux_sym_1068)
    (h_step_19888.h_step_40495 T hV j hj
      (aux_sym_694.auxDef_1994 hres aux_lem_30184 T j hj hb s hpr aux_sym_1068))
    (aux_le_lem_8886 hres h_step_19888 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr aux_sym_1068)
    rfl
    (comap_subset_lem hres h_step_19888 T hV j hj hb s hpr aux_sym_1068)
    (fun t _ => aux_subset_lem_168 hres h_step_19888 T j hj hb s hpr aux_sym_1068 t)
    (comap_lem_39 hres h_step_19888 T hV j hj hb s hpr aux_sym_1068)
    (comap_lem hres h_step_19888 T j hj hb s hpr aux_sym_1068)
    (aux_lt_lem_967 hres T j hj hb s hpr aux_sym_1068)
    (aux_eq_lem_9162 hres h_step_46701 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr aux_sym_1068 hfin)
    (sheaf_comap_lt_lem hres h_step_46701 h_step_19888 T hV hO hD j hj aux_sym_8036 hb h_step_756 s hpr aux_sym_1068 h_step_35614)

theorem sheaf_comap_ne_zero_lem
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_19888 : SchemeSheafComapStruct5 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.dim ≤ n → T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((auxDef_8794 hres).auxDef_9332 L j T).length,
              schemeSheafDef_14 (((auxDef_8794 hres).auxDef_9332 L j T).schemeDef_142 t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((auxDef_8794 hres).auxDef_9332 L j T).isoZero.hom ∧
          (∀ t < ((auxDef_8794 hres).auxDef_9332 L j T).length,
              ((((auxDef_8794 hres).auxDef_9332 L j T).center t).support :
                  Set ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 t)) ⊆
                ((D t).support : Set ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 t))) ∧
          (b = true →
            0 < ((auxDef_8794 hres).auxDef_9332 L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((auxDef_8794 hres).auxDef_9332 L j T).center 0).support :
                Set ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 0)))) ∧
            D 1 = (D 0).comap (((auxDef_8794 hres).auxDef_9332 L j T).aux_sym_1013 0)) ∧
          (∀ t < ((auxDef_8794 hres).auxDef_9332 L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                schemeSheafDef_9 (((auxDef_8794 hres).auxDef_9332 L j T).aux_sym_1013 t)
                  (((auxDef_8794 hres).auxDef_9332 L j T).center t) (D t)) ∧
          (aux_sym_2398 ((auxDef_8794 hres).auxDef_9332 L j T).sheafDef_6 T.mult ∩
              ((D ((auxDef_8794 hres).auxDef_9332 L j T).length).support :
                Set ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136
                  ((auxDef_8794 hres).auxDef_9332 L j T).length)) = ∅) ∧
          (∀ t < ((auxDef_8794 hres).auxDef_9332 L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              AuxNs2963 J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((auxDef_8794 hres).auxDef_9332 L j T).iUnionDef_6 j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((auxDef_8794 hres).auxDef_9332 L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              AuxNs3813 (D t).subscheme
                ((D t).subschemeι ≫ ((auxDef_8794 hres).auxDef_9332 L j T).schemeDef_142 t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((auxDef_8794 hres).auxDef_9332 L j T).iUnionDef_6 j t)
                ((((auxDef_8794 hres).auxDef_9332 L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have h_step_44714 : AlgebraicGeometry.IsNoetherian T.scheme :=
    aux_sym_694.aux_lem_10426 T hV
  show sheafComapDef_17 T j hj ((auxDef_8794 hres).auxDef_9332 L j T)
  rw [aux_lem_4901 hres L j T]
  by_cases hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [aux_sym_694.aux_eq_lem_8611 hres aux_lem_30184 T
      (fun S _ => L S) j hj hcs]
    exact of_comap_lem j hj
      (schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary)
      (eq_zero_of_scheme_sheaf_lem_3 T.aux_sym_535 T.ideal T.mult T.boundary)
      (h_step_19888.h_step_40495 T hV j hj
        (schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary)) hcs
  · have h_step_20576 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j T hV hj hO hD hcs with
      ⟨htop, hpr, h_step_40862, heq⟩ | ⟨aux_sym_8036, hb, hpr, h_step_40862, heq⟩
    · have h_step_756 : (aux_sym_694.auxDef_12070 T j hj).AuxNs91 :=
        h_step_46701.fld_2452 T hV hO hD j hj htop
      have h_step_4443 : (aux_sym_694.auxDef_12070 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV h_step_20576 j hj
          (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)) hdim
      have hfin : aux_sym_2398 ((L (aux_sym_694.auxDef_12070 T j hj)).ideal
          (L (aux_sym_694.auxDef_12070 T j hj)).length) T.mult = ∅ := by
        have hr := hL.aux_sym_1737 (aux_sym_694.auxDef_12070 T j hj) h_step_756 h_step_4443
        rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390] at hr
        exact hr
      rw [heq h_step_40862]
      exact aux_lem_12137 hres h_step_46701 h_step_19888 T hV hO hD j hj htop h_step_756
        (L (aux_sym_694.auxDef_12070 T j hj)) hpr h_step_40862
        (fun t ht => hL.cert (aux_sym_694.auxDef_12070 T j hj) h_step_756 h_step_4443 t ht) hfin
    · have h_step_756 : (aux_sym_694.auxDef_6088 T j hj).AuxNs91 :=
        h_step_46701.fld_1679 T hV hO hD j hj aux_sym_8036
      have h_step_4443 : (aux_sym_694.auxDef_6088 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV h_step_20576 j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)) hdim
      have hfin : aux_sym_2398 ((L (aux_sym_694.auxDef_6088 T j hj)).ideal
          (L (aux_sym_694.auxDef_6088 T j hj)).length) T.mult = ∅ := by
        have hr := hL.aux_sym_1737 (aux_sym_694.auxDef_6088 T j hj) h_step_756 h_step_4443
        rw [AuxNs4161.aux_iff_lem_1403, AuxNs4161.aux_eq_lem_7390] at hr
        exact hr
      rw [heq h_step_40862]
      exact aux_lem_25210 hres h_step_46701 h_step_19888 T hV hO hD j hj aux_sym_8036 hb h_step_756
        (L (aux_sym_694.auxDef_6088 T j hj)) hpr h_step_40862
        (fun t ht => hL.cert (aux_sym_694.auxDef_6088 T j hj) h_step_756 h_step_4443 t ht) hfin

end AuxNs6572

end
