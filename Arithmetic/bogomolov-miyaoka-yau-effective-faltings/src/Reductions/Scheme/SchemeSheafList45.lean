import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListLe4
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafIdeal7
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList31
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

theorem of_sheaf_list_lem_8 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t := by
  show (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) ≫ T.aux_sym_535 =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535)
  rw [AuxStruct155.aux_sym_4439, Category.assoc]

theorem scheme_of_sheaf_list_lem_4 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) :=
  of_scheme_lem_81 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t ht

namespace AuxNs871

private theorem SchemeSheafNs11.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (M : List β) (L : List α) (i : ℕ) (hi : i < L.length)
    (h : i < (L.map f ++ M).length) :
    (L.map f ++ M)[i]'h = f (L[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem aux_decl_289 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (ht : t < s.length) :
    AuxNs871 hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr
  have aux_sym_3522 : AuxNs5124 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) :=
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).fld_1324 t (by rw [hlen]; exact ht)
  have h_step_41969 : AlgebraicGeometry.IsNoetherian
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_step_12923 : TopologicalSpace.NoetherianSpace
      ↥((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_step_10318 : AlgebraicGeometry.IsLocallyNoetherian
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have h_step_56078 : AlgebraicGeometry.IsNoetherian
      ((AuxNs3839.aux_decl_829 s).toAuxStruct155.obj (t + 1)) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hV s (t + 1) (by omega)
  have h_step_9210 : AlgebraicGeometry.IsLocallyNoetherian
      ((AuxNs3839.aux_decl_829 s).toAuxStruct155.obj (t + 1)) := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_10591.aux_lem_11369
  have h_step_42468 : AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) :=
    h_step_10591.of_sheaf_list_lem_18 hlift ht
  have h_step_20327 : AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ::
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) :=
    h_step_10591.scheme_of_sheaf_list_lem_2 hlift ht
  have h_step_21081 : Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t :=
    scheme_le_of_sheaf_list_lem hres hno T j hj I₀ E₀ s hpr t
  have h_step_36074 : Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) :=
    scheme_of_sheaf_list_lem_4 hres hno T j hj I₀ E₀ s hpr t ht
  have hps : schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t :=
    of_sheaf_list_lem_8 hres hno T j hj I₀ E₀ s hpr t
  have h_step_33567 : AlgebraicGeometry.Smooth
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    aux_lem_11688 h_step_42468 aux_sym_3522
  have h_step_22361 : AlgebraicGeometry.Smooth
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact h_step_33567
  have h_step_35586 : AuxNs918 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)) := by
    rw [hps, AuxStruct155.of_scheme_sheaf_lem_39]
    exact of_scheme_sheaf_lem_56
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) aux_sym_3522 h_step_10591.fld_1306 h_step_42468
  have h_step_26603 : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).length := h_step_10591.fld_1214
  have hidx : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)).length := by
    have h1 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).length = E₀.length + t :=
      AuxStruct155.eq_of_scheme_sheaf_lem_80 _ _ _
    have h2 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)).length
        = E₀.length + (t + 1) := AuxStruct155.eq_of_scheme_sheaf_lem_80 _ _ _
    omega
  have h_step_34430 : j < (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).map
      (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact h_step_26603
  have hj2 : j < ((((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).map
        (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have h_step_29053 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [h_step_36074, ← h_step_10591.fld_2965]
    refine (List.getElem_of_eq
      (AuxStruct155.of_scheme_sheaf_lem_39 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact SchemeSheafNs11
      (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))
      [schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) j h_step_26603 hj2
  have aux_sym_4296 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).comap
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t]
    exact comap_eq_of_scheme_sheaf_lem_158
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)).eraseIdx j =
      List.map (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) ++
        [schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [AuxStruct155.of_scheme_sheaf_lem_39, List.eraseIdx_append_of_lt_length h_step_34430, List.eraseIdx_map]
  have hB := list_comap_of_scheme_lem_8
    (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.aux_sym_1013 t)
    (aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t) h_step_36074
    (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) h_step_20327 h_step_21081 aux_sym_3522
  have h_step_30225 : List.map
      (fun D => D.comap (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, h_step_10591.h_step_26412, aux_sym_4296]
    exact (s.fld_44 t ht).symm
  have h_step_10229 : ∀ l, l ≤ T.mult →
      sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => h_step_10591.le_of_sheaf_list_lem_6 h_step_43223 hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    AuxStruct155.comap_of_scheme_sheaf_lem_29 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr)
      (schemeSheafDef_58 T.base T.aux_sym_535 l I₀) (T.mult - l) t
      (h_step_10591.sheaf_comap_exists_of_list_lem h_step_43223 hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, h_step_30225, h_step_35586, h_step_29053, h_step_22361⟩
  · intro l hl i hi
    by_cases aux_sym_6565 : i < t
    · exact h_step_10591.fld_932 l hl i aux_sym_6565
    · have h_step_15621 : i = t := by omega
      rw [h_step_15621]
      exact h_step_10591.sheaf_comap_exists_of_list_lem       h_step_43223 hm hV hlift ht l hl
  · intro h_step_21343 h_step_29360 n hn
    have h_step_1475 : AlgebraicGeometry.Smooth
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_step_21343
    have h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) := h_step_29360
    have hest : ∀ m, m < T.mult →
        schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) m
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, schemeSheafDef_30 T.base
            (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [of_sheaf_list_lem_45]
      exact h_step_10591.aux_sym_3780 m hm'
    have key := of_scheme_sheaf_lem_200
      T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t))
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)
      h_step_20327 h_step_21081 aux_sym_3522 T.mult
      (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) h_step_10229 hest
      (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : schemeSheafDef_58 T.base
          (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1)) =
        schemeSheafDef_58 T.base
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) n
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [of_sheaf_list_lem_45]
      exact eq_of_scheme_sheaf_lem_376
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
          schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, schemeSheafDef_30 T.base
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
          (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, schemeSheafDef_30 T.base
          (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [h_step_36074]
      exact iSup_congr fun l => iSup_congr fun _ =>
        eq_of_scheme_sheaf_lem_169
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
          (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))

end AuxNs871

end aux_sym_694

end AuxNs6572

end
