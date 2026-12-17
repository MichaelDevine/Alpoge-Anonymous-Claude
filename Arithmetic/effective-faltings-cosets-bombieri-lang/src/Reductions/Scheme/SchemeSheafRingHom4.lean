import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList42
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafDerivationMem
import Reductions.Scheme.SchemeSheafMvpolyEq9
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.General.RingHom
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeComapLe
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeMod13
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafComap3
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinsetEq7
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafSubmoduleEq4
import Reductions.Derivation.DerivationSubmoduleIdeal2
import Reductions.Scheme.SchemeSheafIdealMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption2
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSubmoduleIdealEq
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafIdeal5
import Reductions.Scheme.SchemeSheafComap9
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafRingHomEq
import Reductions.Scheme.SchemeSheafComapEq5
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafComap17
import Reductions.Scheme.SchemeSheafSubmodule6
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafFinsetEq4
import Reductions.General.AuxLemmas6
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafRingHom9
import Reductions.Scheme.SchemeSheafList9
import Reductions.Scheme.SchemeSheafList53
import Reductions.Scheme.SchemeComap
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafList7
import Reductions.Scheme.SchemeSheafComapEq7
import Reductions.Scheme.SchemeSheafIdeal25
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafList47
import Reductions.Scheme.SchemeSheafList23
import Reductions.Scheme.SchemeSheafRingHom7
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafListEq6
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafListEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572.SchemeSheafNs14

theorem aux_lem_3775 : AuxStruct39.{u} :=
  aux_lem_21927 aux_sym_1273.{u} aux_sym_3830.{u}

theorem aux_lem_29837 : schemeSheafListDef_27.{u} := by
  apply AuxNs6572.scheme_comap_eq_of_sheaf_lem_7

theorem aux_lem_11958 : AuxNs6528.schemeDef_15.{u} := by
  rw [AuxNs6528.scheme_iff_lem_6]
  intro T hV Y q h aux_sym_4595 hqc hq
  have : AlgebraicGeometry.Smooth h := aux_sym_4595
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact AuxNs6492.of_scheme_lem_521 T hV Y q h hq

theorem aux_lem_9806 : AuxNs6228.ringHomDef_18.{u} := by
  unfold AuxNs6572.AuxNs6228.ringHomDef_18
  intros
  apply AuxNs6492.of_ring_hom_lem_217
  all_goals assumption

theorem aux_lem_29861 : AuxNs6228.ringHomDef_117.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := by assumption
  exact AuxNs6572.scheme_comap_of_sheaf_lem_17 T.aux_sym_535 (CommRingCat.ofHom f) T.ideal y

private theorem comap_eq_of_scheme_sheaf_lem_222
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (aux_sym_861 : X ⟶ Spec (CommRingCat.of k))
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth aux_sym_861] [AlgebraicGeometry.Smooth aux_sym_9633]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q aux_sym_9633 aux_sym_861 (schemeRingHomDef_25 k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    schemeSheafDef_58 L aux_sym_9633 r (I.comap q)
      = (schemeSheafDef_58 k aux_sym_861 r I).comap q := by
  have hspec : schemeRingHomDef_25 k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback aux_sym_861 (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd aux_sym_861 (Spec.map (CommRingCat.ofHom f)) = aux_sym_9633 :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := scheme_comap_of_sheaf_lem_16 aux_sym_861 (CommRingCat.ofHom f) r I
  have h2 := comap_eq_of_scheme_sheaf_lem_13 L
      (pullback.snd aux_sym_861 (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have aux_sym_514 : (schemeSheafDef_58 k aux_sym_861 r I).comap
        (e.hom ≫ pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f)))
      = ((schemeSheafDef_58 k aux_sym_861 r I).comap
          (pullback.fst aux_sym_861 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, aux_sym_514, h2, key]

theorem aux_lem_8301 : schemeSheafRingHomDef.{u} := by
  unfold schemeSheafRingHomDef
  intros
  apply comap_eq_of_scheme_sheaf_lem_222 <;> assumption

theorem of_ring_hom_lem_129 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.aux_sym_125 K f).aux_sym_535)
    (hB : T.auxDef_9185 hV.fld_2769) :
    (T.aux_sym_125 K f).auxDef_9185 hft := by
  have : CharZero T.base := f.charZero
  have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hV.fld_2769
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    clear hB
    cases hV
    assumption
  have h_step_37316 : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.aux_sym_535
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : AuxNs6572.AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult := hB
  have hgoal : AuxNs6572.AuxNs2537 K
      (CategoryTheory.Limits.pullback.snd T.aux_sym_535
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.aux_sym_535
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply AuxNs6572.of_sheaf_lem_11
    intro i hi
    rw [AuxNs6572.scheme_comap_of_sheaf_lem_16 (L := K) T.aux_sym_535
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact AuxNs6572.AuxNs2537.aux_sym_32 T.base T.aux_sym_535 hB' hi
  exact hgoal

theorem aux_lem_9489 : AuxNs2242.auxDef_9576.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      AuxNs6492.AuxNs1775 T.boundary L → (T.aux_sym_5079 L).AuxNs91 := by
    intro L hL
    have hL' := hL.symm
    apply AuxNs6492.aux_lem_28706 <;> assumption
  rw [AuxNs2495.aux_ne_lem_22]
  apply key
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17]
  simp [AuxNs6492.schemeSheafListDef_7, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem sheaf_eq_of_list_lem {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    AuxNs6572.sheafListDef_4 ((⊤ : X.IdealSheafData) :: L) = AuxNs6572.sheafListDef_4 L := by
  simp [AuxNs6572.sheafListDef_4]

private theorem eq_of_scheme_sheaf_lem_299 {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    AuxNs6572.sheafListDef_4 (D :: L) = D :: AuxNs6572.sheafListDef_4 L := by
  simp [AuxNs6572.sheafListDef_4, hD]

private theorem list_eq_of_scheme_sheaf_lem {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    AuxNs6572.sheafListDef_4 (List.map f (List.filter p L) ++ R)
      = AuxNs6572.sheafListDef_4 (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases h_step_5827 : p D = true
      · rw [List.filter_cons, if_pos h_step_5827, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases h_step_9062 : f D = ⊤
        · rw [h_step_9062, sheaf_eq_of_list_lem, sheaf_eq_of_list_lem]
          exact ih
        · rw [eq_of_scheme_sheaf_lem_299 h_step_9062, eq_of_scheme_sheaf_lem_299 h_step_9062, ih]
      · have h_step_720 : D = ⊤ := hp D (by simpa using h_step_5827)
        rw [List.filter_cons, if_neg h_step_5827, List.map_cons, List.cons_append, h_step_720, hf,
          sheaf_eq_of_list_lem]
        exact ih

private theorem list_eq_of_scheme_sheaf_lem_2 {X : Scheme.{u}}
    (d : AuxStruct155 X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    AuxNs6572.sheafListDef_4 (d.aux_sym_5934 (List.filter p L) i)
      = AuxNs6572.sheafListDef_4 (d.aux_sym_5934 L i) := by
  rw [AuxStruct155.sheaf_list_eq_of_scheme_lem_12 d (List.filter p L) i,
    AuxStruct155.sheaf_list_eq_of_scheme_lem_12 d L i]
  exact list_eq_of_scheme_sheaf_lem (d.aux_sym_166 i)
    (d.eq_of_scheme_lem_92 i) p hp (d.aux_sym_5934 [] i) L

theorem of_sheaf_lem_44 (T : AuxNs6492.{u}) (_hV : T.AuxNs91)
    (d : AuxStruct155 T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.AuxNs5738 T.aux_sym_535 I m (AuxNs2495.aux_decl_30 T).boundary) :
    d.AuxNs5738 T.aux_sym_535 I m T.boundary := by
  refine ⟨h.aux_sym_1817, h.fld_1330, h.aux_sym_4760, ?_⟩
  intro i hi
  have key : AuxNs6572.sheafListDef_4 (d.aux_sym_5934 (AuxNs2495.aux_decl_30 T).boundary i)
      = AuxNs6572.sheafListDef_4 (d.aux_sym_5934 T.boundary i) := by
    rw [AuxNs2495.aux_ne_lem_35]
    refine list_eq_of_scheme_sheaf_lem_2 d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact of_scheme_sheaf_lem_300 _ _ _ _ key (h.aux_sym_2162 i hi)

theorem aux_lem_3123 : AuxNs2242.auxDef_10311.{u} := by
  intro T hV d h
  exact of_sheaf_lem_44 T hV d T.ideal T.mult h

theorem aux_lem_20029 : schemeSheafComapDef_29.{u} := by
  intro k _ W p N μ Mem Z h
  exact AuxNs6572.AuxNs1066.ctorSchemeSheaf (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem aux_lem_21813 : schemeSheafComapDef_9.{u} := by
  unfold AuxNs6572.schemeSheafComapDef_9
  intros
  exact AuxNs6572.comap_of_scheme_sheaf_lem_10 _ _ _
      (AuxNs6572.of_scheme_sheaf_lem_179 _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem aux_lem_11523 : SchemeSheafNs17.schemeSheafComapDef_26.{u} :=
  aux_lem_31122 aux_lem_21813.{u}

theorem aux_lem_13710 : schemeSheafComapDef_8.{u} := by
  unfold schemeSheafComapDef_8
  intros
  apply AuxNs6572.AuxNs4589.comap_of_scheme_sheaf_lem_13
  assumption

private theorem of_scheme_sheaf_lem_239 (htf : AuxStruct39.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : AuxNs6572.SheafStruct I m) :
    AuxNs6572.AuxNs5816 k p (AuxNs6572.schemeSheafDef_39 k p I m) (AuxNs6572.auxDef_11915 m) := by
  apply AuxNs6572.of_sheaf_lem_30
  rw [AuxNs6572.eq_of_sheaf_lem_46, AuxNs6572.eq_of_scheme_sheaf_lem_143]
  exact htf.aux_sym_9565 k X p I m hm hmax
    (AuxNs6572.auxDef_11915 m) (AuxNs6572.aux_le_lem_7100 m)

theorem aux_lem_17233 (htf : AuxStruct39.{u}) :
    SchemeSheafNs17.schemeSheafDef_17.{u} := by
  unfold AuxNs6572.SchemeSheafNs17.schemeSheafDef_17
  intros
  apply of_scheme_sheaf_lem_239 htf
  all_goals assumption

theorem scheme_lem_37 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : schemeSheafDef_14 T.aux_sym_535 (Scheme.Hom.ker e)) :
    (T.aux_sym_5079 [Scheme.Hom.ker e]).AuxNs91 := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have h_step_52795 : AuxNs6572.AuxNs918 T.aux_sym_535 [Scheme.Hom.ker e] :=
    AuxNs6572.of_scheme_sheaf_lem_179 T.aux_sym_535 (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem eq_of_scheme_sheaf_lem_202 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    AuxNs6572.AuxNs2242.schemeSheafListDef_31 L = AuxNs6572.AuxNs6492.schemeSheafListDef_7 L := by
  unfold AuxNs6572.AuxNs2242.schemeSheafListDef_31 AuxNs6572.AuxNs6492.schemeSheafListDef_7
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem eq_of_scheme_lem_438 (S : AuxNs6572.AuxNs6492.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    AuxNs6572.AuxNs2242.schemeDef_205 S q = AuxNs6572.AuxNs3921.schemeComapDef S q := by
  unfold AuxNs6572.AuxNs2242.schemeDef_205 AuxNs6572.AuxNs3921.schemeComapDef
  rw [eq_of_scheme_sheaf_lem_202]
  rfl

theorem aux_lem_30966 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) :
    AuxNs2242.AuxNs703 hinv P A := by
  unfold AuxNs6572.AuxNs2242.AuxNs703
  intro h_step_14244 aux_sym_7472 h_step_366 h_step_12497 hmono B hspec hshift T T' h_step_44540 h_step_51731 S hV hO h_step_30676 H hH h_step_36233 h_step_21010
    X' q aux_sym_4595 hV' h_step_302 h_step_47210 h_step_54377
  have : AlgebraicGeometry.Smooth q := aux_sym_4595
  have heq : AuxNs6572.AuxNs2242.schemeDef_205 S q = AuxNs6572.AuxNs3921.schemeComapDef S q :=
    eq_of_scheme_lem_438 S q
  have hV2 : (AuxNs6572.AuxNs3921.schemeComapDef S q).AuxNs91 := by
    rw [← heq]; exact hV'
  have h_step_16001 : (AuxNs6572.AuxNs3921.schemeComapDef S q).dim ≤ T'.dim := by
    rw [← heq]; exact h_step_302
  have h_step_43708 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (AuxNs6572.AuxNs3921.schemeComapDef S q).aux_sym_535],
      AuxNs6572.AuxNs4589 (AuxNs6572.AuxNs3921.schemeComapDef S q).base
        (AuxNs6572.AuxNs3921.schemeComapDef S q).aux_sym_535 (AuxNs6572.AuxNs3921.schemeComapDef S q).ideal
        (AuxNs6572.AuxNs3921.schemeComapDef S q).mult (H.comap q) := by
    intro inst
    have h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType
        (AuxNs6572.AuxNs2242.schemeDef_205 S q).aux_sym_535 := inst
    exact AuxNs6572.AuxNs2242.of_sheaf_lem heq.symm inst h_step_32010
      (H.comap q) (H.comap q) HEq.rfl h_step_47210
  have h_step_4640 : AuxNs6572.AuxNs918 (AuxNs6572.AuxNs3921.schemeComapDef S q).aux_sym_535
      [H.comap q] :=
    AuxNs6572.AuxNs2242.of_sheaf_list_lem_34 heq.symm [H.comap q] [H.comap q]
      HEq.rfl h_step_54377
  have h_step_7688 := AuxNs6572.AuxNs2242.comap_of_scheme_sheaf_lem_25.{u, u} h_step_14244
    aux_sym_7472 h_step_366 h_step_12497 hinv P hmono A B hspec hshift T T' h_step_44540 h_step_51731 S hV hO h_step_30676 h_step_21010 H hH h_step_36233 q hV2
    h_step_16001 h_step_43708 h_step_4640
  have aux_sym_5024 : (AuxNs6572.AuxNs2495.sheafDef_7 hinv T'
        (AuxNs6572.AuxNs2242.auxDef_658 A T')
        (AuxNs6572.AuxNs2242.schemeDef_205 S q) (H.comap q)).auxDef_2183.toAuxStruct71
      = (AuxNs6572.AuxNs2495.sheafDef_7 hinv T' (AuxNs6572.AuxNs2242.auxDef_658 A T')
        (AuxNs6572.AuxNs3921.schemeComapDef S q) (H.comap q)).auxDef_2183.toAuxStruct71 :=
    eq_of_heq (AuxNs6572.AuxNs2242.of_sheaf_lem_42 hinv T'
      (AuxNs6572.AuxNs2242.auxDef_658 A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => AuxNs6572.AuxNs3978 q z
    (AuxNs6572.AuxNs2495.sheafDef_7 hinv T (AuxNs6572.AuxNs2242.auxDef_658 A T) S
      H).auxDef_2183.toAuxStruct71) aux_sym_5024) h_step_7688

theorem aux_lem_24332 : AuxNs6528.AuxNs1972.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AuxNs6572.SchemeSheafNs18.aux_lem_28474.{u}
  · exact AuxNs6572.SchemeSheafNs18.aux_sym_6798
  · exact AuxNs6572.SchemeSheafNs18.aux_sym_2201
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact AuxNs6572.aux_sym_6173 f hdim
  · exact AuxNs6572.SchemeSheafNs18.aux_sym_9691
  · exact AuxNs6572.SchemeSheafNs18.aux_sym_7585.{u}
  · exact AuxNs6572.SchemeSheafNs18.scheme_sheaf_le_lem_5
  · exact aux_lem_29837.{u}
  · exact AuxNs6572.SchemeSheafNs18.aux_sym_4903
  · intro T hV Y q h aux_sym_4595 hqc hq
    have : AlgebraicGeometry.Smooth h := aux_sym_4595
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact AuxNs6492.of_scheme_lem_521 T hV Y q h hq

theorem aux_lem_14499 : AuxNs2545.{u} :=
  AuxNs6572.AuxNs6528.aux_lem_15143.{u} aux_lem_3775.{u} AuxNs6572.aux_lem_19825.{u}
    aux_lem_11958.{u}

theorem aux_lem_19459 (P : ℕ → Prop) : ringHomDef_78.{u} P := by
  unfold AuxNs6572.ringHomDef_78
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨AuxNs6492.of_ring_hom_lem_217 T hV L f, ?_, ?_, ?_⟩
  · rw [AuxNs6492.eq_of_ring_hom_lem_429 T hV L f]
    exact hP
  · intro y
    have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
      cases hV
      assumption
    have := aux_sym_4595
    have key := AuxNs6572.scheme_comap_of_sheaf_lem_17 (k := T.base) (L := L) T.aux_sym_535
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact of_ring_hom_lem_129 T hV L f hft (hB _)

theorem aux_le_lem_6871 (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A : ℕ → AuxNs588.{u}) (L : AuxNs588.{u})
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L) :
    AuxNs2242.AuxNs2545 hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have h_step_14244 : AuxNs2545.{u} := aux_lem_14499
  have aux_sym_7472 : AuxNs6528.AuxNs1972.{u} := aux_lem_24332
  have hopen : ∀ (k : Type u) [Field k], AuxNs6572.SchemeSheafComapStruct4 k :=
    fun k inst => @AuxNs6572.aux_lem_16089 k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact AuxNs6572.AuxNs1715.aux_lt_lem_603 h_step_14244 hinv (fun d => d ≤ n) hmono A L
      aux_sym_2075 T h i hi
  · intro T h h_step_5457 i hi
    exact AuxNs6572.AuxNs1715.aux_lem_10402 h_step_14244 hopen hinv
      (fun d => d ≤ n) hmono A L aux_sym_2075 T h h_step_5457 i hi
  · intro T h
    exact AuxNs6572.SchemeSheafNs5.aux_exists_lem_233 h_step_14244 aux_sym_7472 hinv
      (fun d => d ≤ n) hmono A L aux_sym_2075
      (aux_lem_17233 aux_lem_3775.{u}) aux_lem_11523.{u} T h
  · intro T h aux_sym_7917 h_step_5457 Y q e aux_sym_5070 _hq hD J h_step_36000 aux_sym_5952
    have : AlgebraicGeometry.IsClosedImmersion e := aux_sym_5070
    exact AuxNs6572.AuxNs3509.scheme_of_sheaf_lem_5 h_step_14244 aux_sym_7472 hinv
      (fun d => d ≤ n) hmono A L aux_sym_2075 T h aux_sym_7917 h_step_5457 e hD J aux_sym_5952
      (scheme_lem_37 T h.valid e hD)
  · intro T h
    exact AuxNs6572.AuxNs1715.aux_eq_lem_1986 h_step_14244 hinv (fun d => d ≤ n) hmono
      A L aux_sym_2075 T h

theorem aux_lem_29452 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) :
    AuxNs2242.auxDef_3012 hinv P A := by
  unfold AuxNs6572.AuxNs2242.auxDef_3012
  intro T h d hd
  have aux_sym_6589 : T.AuxNs91 := h.valid
  have hcz : CharZero T.base := by
    cases aux_sym_6589
    assumption
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    cases aux_sym_6589
    assumption
  have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := aux_sym_6589.fld_2769
  have hsurj : AlgebraicGeometry.Surjective (AuxNs6572.AuxNs3509.auxDef_11962 T aux_sym_6589) :=
    AuxNs6572.AuxNs2242.aux_surjective_lem_43 aux_lem_3775.{u} T h
  have h_step_36207 : AuxNs6572.AuxNs2242.AuxNs6761
      (AuxNs6572.AuxNs3509.auxDef_11962 T aux_sym_6589) :=
    AuxNs6572.SchemeSheafNs24.aux_lem_6591 T aux_sym_6589
  have h_step_5457 : 1 ≤ AuxNs6572.AuxNs3509.auxDef_11811 T := AuxNs6572.aux_le_lem_7100 T.mult
  have h_step_14244 : AuxNs2545.{u} := aux_lem_14499
  have h_step_21305 := AuxNs6572.AuxNs2242.aux_le_lem_1109 hinv A h_step_14244 T h d hd
  have hmax : AuxNs6572.SheafStruct T.ideal T.mult :=
    ⟨(AuxNs6572.iff_of_sheaf_lem_2 T.ideal T.mult).2 h.aux_sym_10154, h.fld_1585⟩
  have key := AuxNs6572.aux_lem_28582 hinv P A T h h_step_36207 h_step_5457 d hd h_step_21305.1 h_step_21305.2
    (fun D i hi =>
      AuxNs6572.AuxNs2242.aux_lem_21746 hinv A T h d D i hi)
  have h_step_44906 : AuxNs6572.AuxNs3509.auxDef_710 T aux_sym_6589
      = AuxNs6572.schemeSheafDef_39 T.base T.aux_sym_535 T.ideal T.mult :=
    AuxNs6572.AuxNs3509.aux_eq_lem_7653 T aux_sym_6589
  have htm : AuxNs6572.AuxNs3509.auxDef_11811 T = AuxNs6572.auxDef_11915 T.mult := rfl
  have aux_sym_4295 : d.AuxNs5738 T.aux_sym_535 (AuxNs6572.schemeSheafDef_39 T.base T.aux_sym_535 T.ideal T.mult)
      (AuxNs6572.auxDef_11915 T.mult) T.boundary := by
    rw [← h_step_44906, ← htm]
    exact key
  exact ((aux_lem_3775.{u}.aux_sym_7664 T.base T.scheme T.aux_sym_535 T.ideal T.mult
    aux_sym_6589.one_le_mult hmax T.boundary d).1).mpr aux_sym_4295

private theorem aux_lem_1657 (P : ℕ → Prop) :
    AuxNs2242.auxDef_3422.{u} P := by
  intro T h
  exact ⟨AuxNs2242.aux_surjective_lem_43 aux_lem_3775.{u} T h,
    AuxNs2242.aux_lem_22020 T h⟩

private theorem of_scheme_lem_131
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem of_scheme_lem_58
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem of_sheaf_ring_hom_lem_3
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : ℕ → AuxNs588.{u})
    (L : AuxNs588.{u})
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (hP' : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n) :
    AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f))
      (AuxNs2242.auxDef_12531 hinv A
        ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv A T).toAuxStruct71 := by
  have hcz : CharZero T.base := f.charZero
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    cases hV
    assumption
  have h_step_21186 : AlgebraicGeometry.Flat (schemeRingHomDef_25 T.base K f) := inferInstance
  have aux_sym_10493 : AlgebraicGeometry.Flat
      (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) :=
    of_scheme_lem_58 (P := @AlgebraicGeometry.Flat.{u}) _ _ h_step_21186
  have h_step_40586 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x
        = aux_sym_9990 T.ideal ((pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) x) :=
    AuxNs6572.scheme_comap_of_sheaf_lem_17 T.aux_sym_535 (CommRingCat.ofHom f) T.ideal
  have h_step_17893 : aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
      ((T.aux_sym_125 K f).aux_sym_5079 E').mult
      = (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) ⁻¹' aux_sym_2398 T.ideal T.mult :=
    AuxNs6572.scheme_comap_of_sheaf_lem_18 T.aux_sym_535 (CommRingCat.ofHom f) T.ideal T.mult
  have h_step_30401 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x
        ≤ ((((T.aux_sym_125 K f).aux_sym_5079 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_40586 x]
    exact hO _
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · have h_step_39259 : aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
        ((T.aux_sym_125 K f).aux_sym_5079 E').mult = ∅ := by
      rw [h_step_17893, hemp]
      exact Set.preimage_empty
    refine AuxNs6572.AuxNs1146.of_scheme_lem_524 _ _ _ ?_ ?_
    · exact AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
        ((T.aux_sym_125 K f).aux_sym_5079 E') hV' hP' h_step_30401 h_step_39259
    · exact AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : AuxNs2242.AuxNs327 (fun d => d ≤ n) T := ⟨hP, hO, aux_sym_8036, hV⟩
    have h_step_21193 : (aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
        ((T.aux_sym_125 K f).aux_sym_5079 E').mult).Nonempty := by
      rw [h_step_17893]
      exact Set.Nonempty.preimage aux_sym_8036
        (AuxNs6572.AuxNs6228.surjective_of_ring_hom_lem T K f).1
    have h_step_42246 : AuxNs2242.AuxNs327 (fun d => d ≤ n)
        ((T.aux_sym_125 K f).aux_sym_5079 E') := ⟨hP', h_step_30401, h_step_21193, hV'⟩
    have h_step_51492 : (AuxNs6572.AuxNs2495.aux_decl_30 T).AuxNs91 := aux_lem_9489.{u} T hV
    have h_step_21074 : AuxNs2242.AuxNs327 (fun d => d ≤ n) (AuxNs6572.AuxNs2495.aux_decl_30 T) :=
      hyp.aux_lem_9489 aux_lem_9489.{u}
    have h_step_54458 : AuxNs6572.AuxNs2495.aux_decl_30 ((T.aux_sym_125 K f).aux_sym_5079 E')
        = (AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f) :=
      AuxNs6572.AuxNs6228.eq_of_sheaf_ring_hom_lem T K f E' hE
    have h_step_22206 : AuxNs2242.AuxNs327 (fun d => d ≤ n)
        ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) := by
      rw [← h_step_54458]
      exact h_step_42246.aux_lem_9489 aux_lem_9489.{u}
    have h_step_53300 : ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
        (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)).AuxNs91 := h_step_22206.valid
    have h_step_38058 : (AuxNs6572.AuxNs3509.auxDef_9862
        ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300).AuxNs91 :=
      AuxNs6572.AuxNs1715.aux_lem_16126 aux_lem_14499 (fun d => d ≤ n) _ h_step_22206
    have h_step_31245 : (AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T)
        h_step_51492).AuxNs91 :=
      AuxNs6572.AuxNs1715.aux_lem_16126 aux_lem_14499 (fun d => d ≤ n) _ h_step_21074
    have h_step_2234 : ((AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T)
        h_step_51492).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))).AuxNs91 :=
      AuxNs6492.of_ring_hom_lem_217 _ h_step_31245 K
        (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
          (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))
    have h_step_25156 : AlgebraicGeometry.IsNoetherian
        (AuxNs6572.AuxNs3509.auxDef_9862
          ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300).scheme := h_step_38058.aux_lem_606
    have aux_sym_10309 : AlgebraicGeometry.IsNoetherian
        ((AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))).scheme := h_step_2234.aux_lem_606
    have h_step_46282 : AlgebraicGeometry.QuasiCompact
        (AuxNs6572.AuxNs3509.auxDef_11962
          ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300) := by
      constructor
      intro U hU aux_sym_3777
      have hns : TopologicalSpace.NoetherianSpace
          ↥(AuxNs6572.AuxNs3509.auxDef_9862
            ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
              (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_step_50508 : AlgebraicGeometry.QuasiCompact
        ((AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))).aux_sym_535 := by
      constructor
      intro U hU aux_sym_3777
      have hns : TopologicalSpace.NoetherianSpace
          ↥((AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T)
              h_step_51492).aux_sym_125 K
            (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
              (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_step_47450 : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (AuxNs6572.AuxNs3509.auxDef_11962
            ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
              (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300)
          (AuxNs6572.AuxNs6228.ringHomDef_144 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))) :=
      of_scheme_lem_131 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        h_step_46282
    have h_step_46309 : AlgebraicGeometry.Etale
        (pullback.snd
          (AuxNs6572.AuxNs3509.auxDef_11962
            ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
              (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300)
          (AuxNs6572.AuxNs6228.ringHomDef_144 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))) :=
      of_scheme_lem_131 (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have h_step_24716 : ((AuxNs6572.AuxNs3509.auxDef_9862 (AuxNs6572.AuxNs2495.aux_decl_30 T)
        h_step_51492).aux_sym_125 K
          (AuxNs6572.AuxNs6228.ringHomDef_145 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f))).dim ≤ (T.aux_sym_125 K f).dim := by
      rw [AuxNs6492.eq_of_ring_hom_lem_429 _ h_step_31245, AuxNs6492.eq_of_ring_hom_lem_429 T hV]
      have h1 := AuxNs6572.SchemeSheafNs24.aux_le_lem_6586 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492
      rw [AuxNs6572.AuxNs2495.aux_eq_lem_6408] at h1
      exact h1
    have h_step_17798 := AuxNs6572.aux_sym_6173
      (pullback.snd
        (AuxNs6572.AuxNs3509.auxDef_11962
          ((AuxNs6572.AuxNs2495.aux_decl_30 T).aux_sym_125 K
            (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)) h_step_53300)
        (AuxNs6572.AuxNs6228.ringHomDef_144 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492 K
          (AuxNs6572.AuxNs6228.ringHomDef_85 T K f)))
      h_step_2234.aux_lt_lem_893
    exact AuxNs6572.AuxNs6228.of_sheaf_ring_hom_lem_8
      aux_lem_14499 aux_lem_24332 (aux_lem_17233 aux_lem_3775.{u})
      aux_lem_11523.{u} aux_lem_8301.{u} aux_lem_9806.{u} aux_lem_29861.{u}
      AuxNs6572.AuxNs6228.aux_lem_31588.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L aux_sym_2075 (aux_lem_19459 (fun d => d ≤ n))
      (aux_le_lem_6871 hinv n A L aux_sym_2075) (aux_lem_29452 hinv (fun d => d ≤ n) A)
      (aux_lem_1657 (fun d => d ≤ n)) aux_lem_9489.{u} aux_lem_3123.{u}
      T hV hP hO K f E' hE hV' hP' h_step_24716
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_step_47450 h_step_50508)
      (le_trans h_step_17798 h_step_24716)

private theorem aux_lt_lem_1148
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (aux_sym_9274 : AuxNs2242.AuxNs2545 hinv P A)
    (h_step_23904 : AuxNs2242.auxDef_3012 hinv P A)
    (S : AuxNs6492.{u}) (hS : AuxNs2242.AuxNs327 P S) :
    ∀ i < (AuxNs2242.auxDef_12531 hinv A S).toAuxStruct71.length,
      (AuxNs2242.auxDef_12531 hinv A S).toAuxStruct71.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    AuxNs6572.AuxNs2242.aux_eq_lem_9203 aux_sym_9274 h_step_23904 aux_lem_9489.{u}
      aux_lem_3123.{u} S hS
  rw [heq]
  exact hpb.lt_of_scheme_lem_9
    (aux_sym_9274.aux_sym_3232 _ (hS.aux_lem_9489 aux_lem_9489.{u}))

theorem of_sheaf_ring_hom_lem_7
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : ℕ → AuxNs588.{u})
    (L : AuxNs588.{u})
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (hP' : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) :
    AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f))
      (AuxNs2242.auxDef_12531 hinv A
        ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv A T).toAuxStruct71 := by
  have hstrict := of_sheaf_ring_hom_lem_3 hinv n A L aux_sym_2075 T hV hP hO K f
    E' hE hV' hP'
  have h_step_5457 : ((T.aux_sym_125 K f).aux_sym_5079 E').mult = T.mult := by
    rw [AuxNs6492.eq_of_sheaf_list_lem_26, AuxNs6492.eq_of_ring_hom_lem_217]
  have h_step_30888 : ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
      = T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) := by
    rw [AuxNs6492.eq_of_sheaf_list_lem_14, AuxNs6492.comap_of_ring_hom_lem]
  have h_step_4870 : ∀ x : ↥((T.aux_sym_125 K f).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal x
        ≤ ((((T.aux_sym_125 K f).aux_sym_5079 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_5457]
    exact h_step_27837 x
  by_cases hemp : AuxNs6572.aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal
      ((T.aux_sym_125 K f).aux_sym_5079 E').mult = ∅
  · have hlen' : (AuxNs2242.auxDef_12531 hinv A
        ((T.aux_sym_125 K f).aux_sym_5079 E')).length = 0 :=
      AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
        ((T.aux_sym_125 K f).aux_sym_5079 E') hV' hP' h_step_4870 hemp
    have h_step_10126 : AuxNs6572.aux_sym_2398
        (T.ideal.comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f))) T.mult = ∅ := by
      rw [h_step_30888, h_step_5457] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) :=
      AuxNs6572.AuxNs6228.surjective_of_ring_hom_lem T K f
    have h_step_49096 : AuxNs6572.aux_sym_2398 T.ideal T.mult = ∅ :=
      AuxNs6572.eq_of_scheme_sheaf_lem_320
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base K f)) T.ideal T.mult h_step_10126
    have hlen : (AuxNs2242.auxDef_12531 hinv A T).length = 0 :=
      AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A T hV hP hO
        h_step_49096
    exact AuxNs6572.of_scheme_lem_417 _ _ _ hlen' hlen
  · have h_step_39486 : AuxNs2242.AuxNs327 (fun d => d ≤ n)
        ((T.aux_sym_125 K f).aux_sym_5079 E') :=
      ⟨hP', h_step_4870, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := aux_lt_lem_1148 hinv (fun d => d ≤ n) A
      (aux_le_lem_6871 hinv n A L aux_sym_2075) (aux_lem_29452 hinv (fun d => d ≤ n) A)
      ((T.aux_sym_125 K f).aux_sym_5079 E') h_step_39486
    exact (hstrict.of_scheme_lem_252).aux_lem_132
      (AuxNs6572.AuxStruct71.of_scheme_lem_11 _ hct)

private theorem eq_of_scheme_sheaf_lem_116 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    AuxNs6572.AuxNs6492.schemeSheafListDef_7 (AuxNs6572.AuxNs6492.schemeSheafListDef_7 L)
      = AuxNs6572.AuxNs6492.schemeSheafListDef_7 L := by
  simp [AuxNs6572.AuxNs6492.schemeSheafListDef_7, List.filter_filter]

private theorem of_scheme_sheaf_lem_42 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    AuxNs6572.AuxNs6492.AuxNs1775 (AuxNs6572.AuxNs2242.schemeSheafListDef_31 L) L := by
  rw [AuxNs6572.AuxNs6492.iff_of_scheme_sheaf_lem_17, eq_of_scheme_sheaf_lem_202]
  exact eq_of_scheme_sheaf_lem_116 L

private theorem of_sheaf_list_lem_54 (S : AuxNs6572.AuxNs6492.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.aux_sym_5079 E).AuxNs91)
    (hFE : AuxNs6572.AuxNs6492.AuxNs1775 F E) :
    (S.aux_sym_5079 F).AuxNs91 := by
  have hEF : AuxNs6572.AuxNs6492.AuxNs1775 E F := hFE.symm
  have h2 : ((S.aux_sym_5079 E).aux_sym_5079 F).AuxNs91 := by
    apply AuxNs6572.AuxNs6492.aux_lem_28706 <;> assumption
  exact h2

theorem of_scheme_sheaf_lem_185
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ) (A : ℕ → AuxNs588.{u})
    (L : AuxNs588.{u})
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (hshift : AuxNs3821 (fun d => d ≤ n) A)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.aux_sym_535 = q)
    (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E')
    (hV' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91)
    (hP' : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ∀ x : ↥((T.aux_sym_1880 Y q h).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) :
    AuxNs3978 h
      (AuxNs2242.auxDef_12531 hinv A
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71
      (AuxNs2242.auxDef_12531 hinv A T).toAuxStruct71 := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
    cases hV
    assumption
  have aux_sym_10493 : AlgebraicGeometry.Flat h := inferInstance
  have h_step_32458 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal = T.ideal.comap h :=
    (AuxNs6572.AuxNs6492.eq_of_sheaf_list_lem_14 (T.aux_sym_1880 Y q h) E').trans
      (AuxNs6572.AuxNs6492.comap_eq_of_scheme_lem_35 T Y q h)
  have h_step_52509 : ((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult = T.mult :=
    (AuxNs6572.AuxNs6492.eq_of_sheaf_list_lem_26 (T.aux_sym_1880 Y q h) E').trans
      (AuxNs6572.AuxNs6492.eq_of_scheme_lem_432 T Y q h)
  have h_step_30401 : ∀ x : ↥((T.aux_sym_1880 Y q h).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal x
        ≤ ((((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_step_52509]
    exact h_step_27837 x
  have h_step_17180 : AuxNs6572.AuxNs2242.schemeComapDef_5 hinv (fun d => d ≤ n) A := by
    unfold AuxNs6572.AuxNs2242.schemeComapDef_5
    intros
    apply AuxNs6572.AuxNs2242.of_scheme_comap_lem_2 hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · have h_step_39259 : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult = ∅ := by
      rw [h_step_32458, h_step_52509]
      exact AuxNs6572.AuxNs2242.comap_eq_of_scheme_lem_24 T hV h hemp
    refine AuxNs6572.of_scheme_lem_417 h _ _ ?_ ?_
    · exact AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' hP' h_step_30401 h_step_39259
    · exact AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : AuxNs6572.AuxNs2242.AuxNs327 (fun d => d ≤ n) T := ⟨hP, hO, aux_sym_8036, hV⟩
    by_cases h_step_39259 : aux_sym_2398 (T.ideal.comap h) T.mult = ∅
    · have h_step_24937 : aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult = ∅ := by
        rw [h_step_32458, h_step_52509]
        exact h_step_39259
      have hz : (AuxNs2242.auxDef_12531 hinv A
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).length = 0 :=
        AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E') hV' hP' h_step_30401 h_step_24937
      exact AuxNs6572.AuxNs2242.of_scheme_comap_lem_2 hinv
        (fun d => d ≤ n) A T hyp Y h
        (AuxNs2242.auxDef_12531 hinv A
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71 hz h_step_39259
    · have h_step_21193 : (aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').mult).Nonempty := by
        rw [h_step_32458, h_step_52509]
        exact Set.nonempty_iff_ne_empty.mpr h_step_39259
      have h_step_12365 : AuxNs6572.AuxNs2242.AuxNs327 (fun d => d ≤ n)
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E') := ⟨hP', h_step_30401, h_step_21193, hV'⟩
      have h_step_51492 : (AuxNs6572.AuxNs2495.aux_decl_30 T).AuxNs91 := aux_lem_9489.{u} T hV
      have h_step_45302 : (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E').AuxNs91 := by
        unfold AuxNs6572.AuxNs2242.schemeSheafListDef_28
        exact of_sheaf_list_lem_54 (T.aux_sym_1880 Y q h) E'
          (AuxNs6572.AuxNs2242.schemeSheafListDef_31 E') hV' (of_scheme_sheaf_lem_42 E')
      have h_step_25681 : AuxNs6572.AuxNs2242.AuxNs327 (fun d => d ≤ n)
          (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') :=
        ⟨hP', h_step_30401, h_step_21193, h_step_45302⟩
      have h_step_21074 : AuxNs6572.AuxNs2242.AuxNs327 (fun d => d ≤ n)
          (AuxNs6572.AuxNs2495.aux_decl_30 T) := hyp.aux_lem_9489 aux_lem_9489.{u}
      have h_step_31245 : (AuxNs6572.AuxNs3509.auxDef_9862
          (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).AuxNs91 :=
        AuxNs6572.AuxNs1715.aux_lem_16126 aux_lem_14499 (fun d => d ≤ n) _ h_step_21074
      have h_step_22719 : (AuxNs6572.AuxNs3509.auxDef_9862
          (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302).AuxNs91 :=
        AuxNs6572.AuxNs1715.aux_lem_16126 aux_lem_14499 (fun d => d ≤ n) _ h_step_25681
      have aux_sym_10309 : AlgebraicGeometry.IsNoetherian
          (AuxNs6572.AuxNs3509.auxDef_9862
            (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).scheme := h_step_31245.aux_lem_606
      have h_step_38524 : AlgebraicGeometry.IsNoetherian
          (AuxNs6572.AuxNs3509.auxDef_9862
            (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302).scheme :=
        h_step_22719.aux_lem_606
      have h_step_29510 : AlgebraicGeometry.IsNoetherian
          (AuxNs6572.AuxNs3509.auxDef_8956
            (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302).aux_sym_134 :=
        h_step_22719.aux_lem_606
      have h_step_47894 : AlgebraicGeometry.IsLocallyNoetherian
          (AuxNs6572.AuxNs3509.auxDef_8956
            (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302).aux_sym_134 :=
        inferInstance
      have h_step_23786 : AlgebraicGeometry.QuasiCompact
          (AuxNs6572.AuxNs3509.auxDef_9862
            (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).aux_sym_535 := by
        constructor
        intro U hU aux_sym_3777
        have hns : TopologicalSpace.NoetherianSpace
            ↥(AuxNs6572.AuxNs3509.auxDef_9862
              (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have h_step_22449 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (AuxNs6572.AuxNs3509.auxDef_11962
              (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302) h) := by
        constructor
        intro U hU aux_sym_3777
        have hns : TopologicalSpace.NoetherianSpace
            ↥(AuxNs6572.AuxNs3509.auxDef_9862
              (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have h_step_47450 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (AuxNs6572.AuxNs3509.auxDef_11962
                (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302) h)
            (AuxNs6572.AuxNs3509.auxDef_11962 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492)) :=
        of_scheme_lem_131 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          h_step_22449
      have h_step_46064 : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (AuxNs6572.AuxNs3509.auxDef_11962
                (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302) h)
            (AuxNs6572.AuxNs3509.auxDef_11962 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492)) :=
        of_scheme_lem_58 (P := @AlgebraicGeometry.Etale.{u}) _ _
          (AuxNs6572.AuxNs3509.aux_lem_16849 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492)
      have h_step_17798 := AuxNs6572.aux_sym_6173
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (AuxNs6572.AuxNs3509.auxDef_11962
              (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302) h)
          (AuxNs6572.AuxNs3509.auxDef_11962 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492))
        h_step_22719.aux_lt_lem_893
      have h_step_3256 : (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E').dim
          = (T.aux_sym_1880 Y q h).dim := rfl
      have h_step_19588 : AuxNs6572.schemeDef_59
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (AuxNs6572.AuxNs3509.auxDef_11962
                (AuxNs6572.AuxNs2242.schemeSheafListDef_28 T q h E') h_step_45302) h)
            (AuxNs6572.AuxNs3509.auxDef_11962 (AuxNs6572.AuxNs2495.aux_decl_30 T) h_step_51492))
          ≤ (T.aux_sym_1880 Y q h).dim := by
        refine le_trans h_step_17798 ?_
        refine le_trans (AuxNs6572.SchemeSheafNs24.aux_le_lem_6586 _ h_step_45302) ?_
        exact le_of_eq h_step_3256
      exact AuxNs6572.AuxNs2242.of_scheme_sheaf_lem_59
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L aux_sym_2075 hshift
        aux_lem_14499 aux_lem_24332 (aux_lem_17233 aux_lem_3775.{u})
        aux_lem_11523.{u} (aux_lem_30966 hinv (fun d => d ≤ n) A) h_step_17180
        (aux_le_lem_6871 hinv n A L aux_sym_2075) (aux_lem_29452 hinv (fun d => d ≤ n) A)
        (aux_lem_1657 (fun d => d ≤ n)) aux_lem_9489.{u} aux_lem_3123.{u}
        T hV hP hO q h hq E' hE hV' hP' h_step_51492 h_step_45302
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_step_47450 h_step_23786)
        h_step_19588

theorem aux_le_lem_1334 (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A : ℕ → AuxNs588.{u}) (L : AuxNs588.{u})
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (hshift : AuxNs3821 (fun d => d ≤ n) A) :
    AuxNs2242.SchemeSheafRingHomStruct4 hinv (fun d => d ≤ n) A L := by
  have h_step_14244 : AuxNs2545.{u} := aux_lem_14499
  have h_step_50221 : AuxNs2242.AuxNs2545 hinv (fun d => d ≤ n) A :=
    aux_le_lem_6871 hinv n A L aux_sym_2075
  have h_step_23904 : AuxNs2242.auxDef_3012 hinv (fun d => d ≤ n) A :=
    aux_lem_29452 hinv (fun d => d ≤ n) A
  refine ⟨aux_lem_3775.{u}.aux_sym_7664, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k h_step_40333 W' W p g hg hsurj N μ Mem Z h_step_35614
    exact @AuxNs6572.of_scheme_sheaf_lem_246 (fun K inst => @AuxNs6572.aux_lem_16089 K inst)
      aux_lem_20029.{u} k h_step_40333 W W' p g hg hsurj N μ Mem Z h_step_35614
  · intro T hV hP hO K hfK h_step_55273 f E' hE hV' hP' h_step_27837
    exact @of_sheaf_ring_hom_lem_7 hinv n A L aux_sym_2075 T hV hP hO K hfK h_step_55273 f E'
      hE hV' hP' h_step_27837
  · intro T hV hP hO K hfK h_step_55273 f E' hE hV' hP' h_step_31664
    exact @of_sheaf_ring_hom_lem_3 hinv n A L aux_sym_2075 T hV hP hO K hfK h_step_55273 f
      E' hE hV' hP'
  · intro T h aux_sym_3338 D i hi
    exact AuxNs6572.AuxNs2242.aux_lem_21746 hinv A T h aux_sym_3338 D i hi
  · intro T h aux_sym_3338 hd
    exact AuxNs6572.AuxNs2242.aux_le_lem_1109 hinv A h_step_14244 T h aux_sym_3338 hd
  · intro T h aux_sym_3338 hd
    have aux_sym_6589 : T.AuxNs91 := h.valid
    have hcz : CharZero T.base := by
      cases aux_sym_6589
      assumption
    have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := by
      cases aux_sym_6589
      assumption
    have h_step_54781 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := aux_sym_6589.fld_2769
    have hsurj : AlgebraicGeometry.Surjective (AuxNs6572.AuxNs3509.auxDef_11962 T aux_sym_6589) :=
      AuxNs6572.AuxNs2242.aux_surjective_lem_43 aux_lem_3775.{u} T h
    have h_step_36207 : AuxNs6572.AuxNs2242.AuxNs6761
        (AuxNs6572.AuxNs3509.auxDef_11962 T aux_sym_6589) :=
      AuxNs6572.SchemeSheafNs24.aux_lem_6591 T aux_sym_6589
    have h_step_5457 : 1 ≤ AuxNs6572.AuxNs3509.auxDef_11811 T := AuxNs6572.aux_le_lem_7100 T.mult
    have h_step_21305 := AuxNs6572.AuxNs2242.aux_le_lem_1109 hinv A h_step_14244 T h aux_sym_3338 hd
    exact AuxNs6572.aux_lem_28582 hinv (fun d => d ≤ n) A T h h_step_36207 h_step_5457 aux_sym_3338 hd h_step_21305.1 h_step_21305.2
      (fun D i hi =>
        AuxNs6572.AuxNs2242.aux_lem_21746 hinv A T h aux_sym_3338 D i hi)
  · intro T hV aux_sym_3338 I m hm
    exact of_sheaf_lem_44 T hV aux_sym_3338 I m hm
  · intro T hV hO s i hi x
    exact AuxNs6572.AuxNs2242.aux_le_lem_4866 h_step_14244 T hV hO s i hi x
  · intro T hV hP hO Y q g h_step_10632 hq E' hE hV' hP' h_step_27837
    exact @of_scheme_sheaf_lem_185 hinv n A L aux_sym_2075 hshift T hV hP hO Y q g h_step_10632
      hq E' hE hV' hP' h_step_27837
  · intro T hV hP hO Y q g h_step_10632 h_step_12184 hq E' hE hV' hP' h_step_27837
    have hpb := @of_scheme_sheaf_lem_185 hinv n A L aux_sym_2075 hshift T hV hP hO Y q g
      h_step_10632 hq E' hE hV' hP' h_step_27837
    refine @AuxNs6572.AuxNs3978.of_scheme_lem_375 _ _ _ h_step_12184 _ _ hpb ?_
    intro i hi
    by_cases hemp : AuxNs6572.aux_sym_2398 T.ideal T.mult = ∅
    · exfalso
      have hlen : (AuxNs6572.AuxNs2242.auxDef_12531 hinv A T).toAuxStruct71.length = 0 :=
        AuxNs6572.AuxNs2242.aux_eq_zero_lem_1807 hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have aux_sym_8036 : (AuxNs6572.aux_sym_2398 T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : AuxNs6572.AuxNs2242.AuxNs327 (fun d => d ≤ n) T := ⟨hP, hO, aux_sym_8036, hV⟩
      obtain ⟨aux_sym_4684, h_step_12493, heq⟩ :=
        AuxNs6572.AuxNs2242.aux_eq_lem_9203 h_step_50221 h_step_23904 aux_lem_9489.{u}
          aux_lem_3123.{u} T hyp
      rw [heq] at hi ⊢
      refine h_step_12493.lt_of_scheme_lem_9 ?_ i hi
      intro l hl
      exact h_step_50221.aux_sym_3232 (AuxNs6572.AuxNs2495.aux_decl_30 T)
        (hyp.aux_lem_9489 aux_lem_9489.{u}) l hl
  · intro T h
    exact AuxNs6572.AuxNs2242.aux_lem_22020 T h
  · intro T h
    exact AuxNs6572.AuxNs2242.aux_surjective_lem_43 aux_lem_3775.{u} T h
  · intro T hV Y q e aux_sym_5070 hq J aux_sym_5952 ε hε
    exact @AuxNs6572.AuxNs2242.scheme_eq_of_sheaf_lem_8 T hV Y q e aux_sym_5070 hq J aux_sym_5952 ε hε
  · intro T aux_sym_6589 hm
    exact AuxNs6572.AuxNs2242.aux_eq_lem_13708 T aux_sym_6589 hm
  · exact aux_lem_9489.{u}
  · intro T hV h_step_21504 Y q e aux_sym_5070 _hq hD
    exact @scheme_lem_37 T hV Y e aux_sym_5070 hD

theorem aux_le_lem_9027 (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (A : ℕ → AuxNs588.{u}) (L L' : AuxNs588.{u})
    (aux_sym_8976 : AuxStruct255 (fun d => d < n) L L')
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L)
    (hshift : AuxNs3821 (fun d => d ≤ n) A) :
    AuxNs3079 (fun d => d ≤ n) (AuxNs2242.auxDef_12531 hinv A) L :=
  AuxNs6572.AuxNs2242.aux_le_lem_9027 hinv n A L L' aux_sym_8976 aux_sym_2075
    (aux_le_lem_6871 hinv n A L aux_sym_2075)
    (aux_le_lem_1334 hinv n A L aux_sym_2075 hshift)

theorem aux_le_lem_4181
    (hres : AuxNs5746.{u}) :
    ∀ (n : ℕ) (A : ℕ → AuxNs588.{u}) (L L' : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L L' →
      (∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L) →
      AuxNs3821 (fun d => d ≤ n) A →
      AuxNs3079 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_7447 A) L := by
  intro n A L L' aux_sym_8976 aux_sym_2075 hshift
  have h : AuxNs3079 (fun d => d ≤ n)
      (AuxNs2242.auxDef_12531 aux_lem_5082.{u} A) L :=
    aux_le_lem_9027 aux_lem_5082.{u} n A L L' aux_sym_8976 aux_sym_2075 hshift
  have heq : (auxDef_8794 hres).auxDef_7447 A
      = AuxNs2242.auxDef_12531 aux_lem_5082.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem aux_le_lem_3681
    (hres : AuxNs5746.{u}) :
    ∀ (n : ℕ) (A : ℕ → AuxNs588.{u}) (L L' : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L L' →
      (∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (A j) L) →
      AuxNs3821 (fun d => d ≤ n) A →
      AuxNs3079 (fun d => d ≤ n) ((auxDef_8794 hres).auxDef_7447 A) L :=
  aux_le_lem_4181 hres
