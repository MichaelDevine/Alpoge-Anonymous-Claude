import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListLe4
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafListIff
import Reductions.Scheme.SchemeSheafIdeal7
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafList45
import Reductions.Scheme.SchemeSheafList34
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

namespace AuxNs5299

private theorem eq_of_list_lem_35 {α β : Type*} (f : α → β) (L : List α) (aux_sym_2152 : List β)
    (L' : List β) (hL : L' = L.map f ++ aux_sym_2152) (i : ℕ) (hi : i < L.length) (hi' : i < L'.length) :
    L'[i]'hi' = f (L[i]'hi) := by
  subst hL
  have h1 : i < (L.map f).length := by simpa using hi
  rw [List.getElem_append_left h1, List.getElem_map]

theorem aux_decl_289 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140}
    {U₀ : (s.toAuxStruct71.auxDef_136 0).Opens} {t : ℕ}
    (hinv : AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (ht : t < s.length) :
    AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ (t + 1) := by
  have h_step_45398 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.aux_lem_11369
  have h_step_41961 : AlgebraicGeometry.IsNoetherian ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t) :=
    of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr t (by omega)
  have h_step_41969 : AlgebraicGeometry.IsNoetherian ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have h_step_56078 : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 (t + 1)) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hV s (t + 1) (by omega)
  have h_step_38299 : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 t) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hV s t (by omega)
  have hci : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    aux_lem_26392 T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have h_step_51868 : AlgebraicGeometry.IsClosedImmersion
      (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) :=
    aux_lem_26392 T j hj I₀ E₀ s hres hno hpr U₀ hU (t + 1)
  have htd : t < (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [eq_of_sheaf_list_lem_15]; exact ht
  have hπ := (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).fld_1324 t htd
  have h_step_29535 := scheme_le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr U₀ hU hm hsupp t ht
  have h_step_4914 := hinv.scheme_of_sheaf_list_lem_2 hlift hm hV hU hsupp ht
  have h_step_42468 := hinv.of_sheaf_list_lem_18 hlift hm hV hU hsupp ht
  have h_step_42894 : AlgebraicGeometry.Smooth
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    aux_lem_11688 h_step_4914 hπ
  have hps : schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t :=
    of_sheaf_list_lem_8 hres hno T j hj I₀ E₀ s hpr t
  have h_step_9795 : Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)) :=
    scheme_lem_69 T j hj I₀ E₀ s hres hno hpr U₀ hU t ht
  have hidx : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1)).length := by
    have h := hinv.fld_1214
    rw [AuxStruct155.eq_of_scheme_sheaf_lem_80] at h ⊢
    omega
  refine ⟨?_, hidx, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | h
    · exact hinv.fld_932 l hl i h
    · subst h
      exact hinv.sheaf_comap_exists_of_list_lem h_step_43223 hm hV hlift hU hsupp ht l hl
  · intro h_step_29360 n hn
    have hest : ∀ m, m < T.mult →
        schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) m
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l, ⨆ _ : l ≤ m, schemeSheafDef_30 T.base
            (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)) (m - l)
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m h_step_52370
      rw [of_sheaf_list_lem_45]
      exact hinv.aux_sym_3780 m h_step_52370
    have hK : ∀ l, l ≤ T.mult →
        sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ≤
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := fun l hl =>
      hinv.le_of_sheaf_list_lem_6 h_step_43223 hm hV hlift hU hsupp ht l hl
    have hK' : ∀ l, l ≤ T.mult →
        schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
            sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1) =
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) := by
      intro l hl
      exact AuxStruct155.comap_of_scheme_sheaf_lem_29 _ _ _ _
        (hinv.sheaf_comap_exists_of_list_lem h_step_43223 hm hV hlift hU hsupp ht l hl)
    have hqc : AlgebraicGeometry.QuasiCompact
        (schemeSheafComapDef_18 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
          (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))) :=
      AuxNs6572.of_scheme_sheaf_lem_135 _ _ _
    have key := of_scheme_sheaf_lem_200
      T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) h_step_4914 h_step_29535 hπ T.mult
      (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) hK hest
      (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have e1 : schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1)) =
        schemeSheafDef_58 T.base
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
            schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1)) :=
      eq_of_scheme_sheaf_lem_376 _ _ hps _ _
    have e2 : ∀ l : ℕ,
        schemeSheafDef_30 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr (t + 1))
            (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))) (n - l)
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1)) =
          schemeSheafDef_30 T.base
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t ≫
              schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
            (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
              (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t))) (n - l)
            (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      intro l
      rw [h_step_9795]
      exact eq_of_scheme_sheaf_lem_169 _ _ hps _ _ _
    rw [e1]
    simp only [e2]
    have h0 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult (t + 1) =
        sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 (t + 1) :=
      (of_sheaf_list_lem_45 hres hno T j hj I₀ E₀ s hpr (t + 1)).symm
    rw [h0]
    exact key
  · have hbs := AuxStruct155.of_scheme_sheaf_lem_39 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr) E₀ t
    have hlen : j < (List.map (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)).length := by
      simpa using hinv.fld_1214
    have h_step_47004 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) =
        (s.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι := by
      rw [comap_lem_40 T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht]
      exact comap_eq_of_scheme_sheaf_lem_158 _ _
    rw [hbs, List.eraseIdx_append_of_lt_length hlen _, List.eraseIdx_map,
      list_comap_of_scheme_lem_8 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)
        (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1))
        (schemeDef_180 T j hj I₀ E₀ s U₀ t)
        (aux_lem_1997 T j hj I₀ E₀ s hres hno hpr U₀ t) h_step_9795
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) h_step_4914 h_step_29535 hπ,
      list_comap_lem_4 T j hj I₀ E₀ s U₀ hV t ht, h_step_47004]
    refine list_eq_of_scheme_sheaf_lem_3 _ ?_ _ _ _ hinv.h_step_26412
    exact AuxNs6572.sheaf_eq_of_scheme_lem_14 _ _
  · rw [hps, AuxStruct155.of_scheme_sheaf_lem_39]
    exact of_scheme_sheaf_lem_56 _ _ _ _ hπ hinv.fld_1306 h_step_42468
  · rw [h_step_9795, ← hinv.fld_2965]
    exact eq_of_list_lem_35
      (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t))
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)
      [schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)]
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (t + 1))
      (AuxStruct155.of_scheme_sheaf_lem_39 _ E₀ t) j hinv.fld_1214 hidx
  · rw [hps]
    exact h_step_42894

end AuxNs5299

end aux_sym_694

end AuxNs6572

end
