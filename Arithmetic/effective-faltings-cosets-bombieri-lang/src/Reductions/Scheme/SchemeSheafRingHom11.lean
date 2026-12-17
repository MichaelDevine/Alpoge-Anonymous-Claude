import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapIff
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListDefs2
import Reductions.Scheme.SchemeSheafRingHomDefs
import Reductions.Scheme.SchemeSheafIdealIff2
import Reductions.Scheme.SchemeSheafRingHom3
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafList49
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafList51
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHom6
import Reductions.Scheme.SchemeSheafList6
import Reductions.Scheme.SchemeSheafFinsetEq8
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

abbrev ringHomDef_122 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).scheme ⟶ T.scheme :=
  pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)

abbrev schemeRingHomDef_3 (T : AuxNs6492.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.aux_sym_125 L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base L f)

private theorem comap_eq_of_scheme_sheaf_lem_104 {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem eq_of_sheaf_lem_54 {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : AuxNs6137 E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, AuxNs6137 E I M' N' → M = M' ∧ N = N') :
    sheafListDef_9 E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, AuxNs6137 E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : AuxNs6137 E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold sheafListDef_9 auxDef_11014
  rw [dif_pos hex]
  exact hNN.symm

private theorem eq_of_scheme_sheaf_lem_393 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    AuxNs6492.mk k A p I m E = AuxNs6492.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem aux_lem_16848 (F : AuxNs588.{u}) (B : AuxNs6492.{u})
    {W U : AuxNs6492.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : AuxNs3978 g (F W).toAuxStruct71 (F B).toAuxStruct71) :
    AuxNs3978 g' (F U).toAuxStruct71 (F B).toAuxStruct71 := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem eq_of_scheme_lem_219 {A B : Scheme.{u}} (e : A ≅ B) : schemeDef_59 A = schemeDef_59 B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [eq_of_scheme_lem_418, eq_of_scheme_lem_418]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem sheaf_comap_of_scheme_lem_2 {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (AuxNs6492.mk k B s J m E).AuxNs91) :
    (AuxNs6492.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).AuxNs91 := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.fld_16
  exact
    { charZero := h.charZero
      fld_2769 := inferInstance
      fld_1223 := comap_of_scheme_sheaf_lem_44 e J h.fld_1223
      one_le_mult := h.one_le_mult
      fld_16 := inferInstance
      smooth := inferInstance
      aux_sym_2968 := comap_of_scheme_sheaf_lem_54 s e E h.aux_sym_2968 }

theorem of_scheme_lem_31 {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : schemeSheafListDef_19 T g)
    (S : AuxNs3259 T g) :
    schemeSheafListDef_19 S.aux_decl_73 S.left := by
  intro B b pB aux_sym_4484 EB hvalid aux_sym_6233 Q a b' hpb A y
  refine hg B (b ≫ S.aux_sym_1010) pB aux_sym_4484 EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        fld_2769 := hvalid.fld_2769
        fld_1223 := hvalid.fld_1223
        one_le_mult := hT.one_le_mult
        fld_16 := hvalid.fld_16
        smooth := hvalid.smooth
        aux_sym_2968 := hvalid.aux_sym_2968 }
  · rw [Category.assoc, S.fld_2102]
    exact aux_sym_6233
  · exact hpb.paste_vert S.isPullback

theorem of_scheme_lem_288 (hG : AuxNs4678.{u}) (T : AuxNs6492.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    schemeSheafListDef_41 T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.aux_lem_25457
  obtain ⟨M, N, hMN⟩ := hG.fld_1749 S.aux_decl_73 S.valid
  have hu1 : ∀ M' N' : S.scheme_fld_23.IdealSheafData,
      AuxNs6137 S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.fld_909 S.aux_decl_73 S.valid M N M' N' hMN h'
  have h1 := sheaf_comap_of_list_lem_2 S.left hMN
  have h_step_14028 : AuxNs6137 E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (iff_of_sheaf_list_lem hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.scheme_fld_5.IdealSheafData,
      AuxNs6137 E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.fld_909 (S.schemeSheafListDef_21 k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' h_step_14028 h'
  rw [eq_of_sheaf_lem_54 h_step_14028 hu2, eq_of_sheaf_lem_54 hMN hu1]

theorem of_scheme_lem_393 (hG : AuxNs4678.{u}) (τ : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : schemeSheafListDef_19 T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    schemeSheafListDef_35 τ T g k' q := by
  intro S h_step_50624 E hE h_step_38
  have : AlgebraicGeometry.Flat S.left := S.aux_lem_25457
  exact of_scheme_sheaf_lem_12 hG.fld_1983 τ S.aux_decl_73 S.scheme_fld_5 k'
    (S.top ≫ q) S.left E h_step_50624 hE.symm h_step_38
    (fun B b pB aux_sym_6233 aux_sym_4484 EB aux_sym_6589 Q a b' hpb A z =>
      of_scheme_lem_31 hT hg S B b pB aux_sym_4484 EB aux_sym_6589 aux_sym_6233 Q a b' hpb A z)

namespace AuxNs3259

theorem of_ring_hom_lem_177 {T : AuxNs6492.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : AuxNs3259 T (ringHomDef_122 T L f)) :
    IsPullback S.left (S.top ≫ schemeRingHomDef_3 T L f) S.aux_sym_535 (schemeRingHomDef_25 T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  rw [S.fld_2102] at h
  exact h

end AuxNs3259

theorem of_ring_hom_lem_9 (hG : AuxNs4678.{u}) (n : ℕ)
    (F h_step_8890 : AuxNs588.{u}) (hF : AuxNs3079 (fun d => d ≤ n) F h_step_8890)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    schemeSheafListDef_51 F n T (ringHomDef_122 T L f) L (schemeRingHomDef_3 T L f) := by
  intro S h_step_26621 E hE hV hd
  have h_step_38835 : schemeSheafListDef_19 T (ringHomDef_122 T L f) :=
    of_ring_hom_lem_63 hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ schemeRingHomDef_3 T L f) S.aux_sym_535
      (schemeRingHomDef_25 T.base L f) := AuxNs3259.of_ring_hom_lem_177 S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.scheme_fld_5 ≅ pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f),
        e.hom ≫ pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.aux_sym_535 (schemeRingHomDef_25 T.base L f) =
            S.top ≫ schemeRingHomDef_3 T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have h_step_55872 : e.inv ≫ S.left = pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have h_step_13669 : e.inv ≫ (S.top ≫ schemeRingHomDef_3 T L f) =
      pullback.snd S.aux_sym_535 (schemeRingHomDef_25 T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have h_step_34213 : ∀ A : S.scheme_fld_23.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, h_step_55872]
  have h_step_30888 : (S.ideal.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by simp
    rw [h, hfst]
  have h_step_39345 : ∀ l : List S.scheme_fld_23.IdealSheafData,
      List.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.scheme_fld_23.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.scheme_fld_23.IdealSheafData =>
            D.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, h_step_34213 a]
  have h_step_4195 : ∀ l : List S.scheme_fld_5.IdealSheafData,
      List.map (fun D : (pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_104 e a]
  have h_step_30676 : S.aux_decl_73.dim ≤ n := le_trans S.dim_le hdim
  have h_step_44876 : S.aux_decl_73.auxDef_7325 := (AuxNs6492.aux_iff_lem_225 _).mpr h_step_26621
  have h_step_31046 : AuxNs6492.AuxNs1775 (S.aux_decl_73.aux_sym_125 L f).boundary
      (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv)) := by
    have h := AuxNs6492.AuxNs1775.map (fun D => D.comap e.inv) (by simp) hE
    rw [h_step_39345] at h
    exact h
  have h0 := sheaf_comap_of_scheme_lem_2 (k := L) e.symm (S.top ≫ schemeRingHomDef_3 T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [h_step_13669, h_step_34213 S.ideal] at h0
  have h_step_34727 : ((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
      (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).AuxNs91 := h0
  have h_step_302 : ((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
      (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : schemeDef_59 S.scheme_fld_5 = schemeDef_59 (pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
      eq_of_scheme_lem_219 e
    show schemeDef_59 (pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have h_step_41486 : ∀ y : ↥(pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f)),
      aux_sym_9990 (S.ideal.comap (pullback.fst S.aux_sym_535 (schemeRingHomDef_25 T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.comap_le_lem_13 hT h_step_38835 h_step_26621 (e.inv y)
    have h3 : aux_sym_9990 ((S.ideal.comap S.left).comap e.symm.hom) y
        = aux_sym_9990 (S.ideal.comap S.left) (e.symm.hom y) :=
      comap_eq_of_scheme_sheaf_lem_133 e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [h_step_34213 S.ideal] at h3
    rw [h3]
    exact hy
  have h_step_41543 : ((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
      (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).auxDef_7325 :=
    (AuxNs6492.aux_iff_lem_225 _).mpr h_step_41486
  have aux_sym_3375 := hF.base_change S.aux_decl_73 S.valid h_step_30676 h_step_44876 L f
    (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv)) h_step_31046 h_step_34727 h_step_302 h_step_41543
  have h_step_35581 : ((((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
        (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).aux_sym_1880
        S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom).aux_sym_5079 E)
      = S.schemeSheafListDef_21 L (schemeRingHomDef_3 T L f) E :=
    eq_of_scheme_sheaf_lem_393 rfl h_step_30888 rfl rfl
  have h_step_41067 : AuxNs6492.AuxNs1775
      ((((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
        (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).aux_sym_1880
        S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom)).boundary E := by
    show AuxNs6492.AuxNs1775
      (List.map (fun D : (pullback S.aux_sym_535 (schemeRingHomDef_25 T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))) E
    rw [h_step_4195]
    exact AuxNs6492.AuxNs1775.aux_sym_169 E
  have h_step_20081 : (((((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
        (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).aux_sym_1880
        S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom)).aux_sym_5079 E).AuxNs91 := by
    rw [h_step_35581]
    exact hV
  have h_step_16001 : (((((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
        (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).aux_sym_1880
        S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom)).aux_sym_5079 E).dim ≤ n := hd
  have h_step_4892 : (((((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
        (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv))).aux_sym_1880
        S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom)).aux_sym_5079 E).auxDef_7325 := by
    rw [h_step_35581]
    exact (AuxNs6492.aux_iff_lem_225 _).mpr
      (fun y => S.comap_le_lem_13 hT h_step_38835 h_step_26621 y)
  have h_step_30602 : AlgebraicGeometry.Smooth e.hom := inferInstance
  have h_step_26494 : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @AuxNs3079.fld_1639 (fun d => d ≤ n) F h_step_8890 hF
    ((S.aux_decl_73.aux_sym_125 L f).aux_sym_5079
      (E.map (fun D : S.scheme_fld_5.IdealSheafData => D.comap e.inv)))
    h_step_34727 h_step_302 h_step_41543 S.scheme_fld_5 (S.top ≫ schemeRingHomDef_3 T L f) e.hom h_step_30602 h_step_26494 hsnd E h_step_41067
    h_step_20081 h_step_16001 h_step_4892
  have hres := aux_sym_3375.of_scheme_lem_183 hstrict
  rw [hfst] at hres
  exact aux_lem_16848 F S.aux_decl_73 h_step_35581 S.left S.left HEq.rfl hres

theorem of_ring_hom_lem_93 (hG : AuxNs4678.{u}) (τ : SchemeSheafListStruct6.{u}) (n : ℕ)
    (F h_step_8890 : AuxNs588.{u}) (hF : AuxNs3079 (fun d => d ≤ n) F h_step_8890)
    (T : AuxNs6492.{u}) (hT : T.AuxNs91) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    SchemeStruct10 τ F n T (ringHomDef_122 T L f) L (schemeRingHomDef_3 T L f) := by
  have aux_sym_10493 : AlgebraicGeometry.Flat (ringHomDef_122 T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)))
  exact ⟨of_ring_hom_lem_9 hG n F h_step_8890 hF T hT hdim L f, aux_sym_10493,
    of_scheme_lem_393 hG τ T hT (ringHomDef_122 T L f)
      (of_ring_hom_lem_63 hG T hT L f) L (schemeRingHomDef_3 T L f),
    of_scheme_lem_288 hG T (ringHomDef_122 T L f) L (schemeRingHomDef_3 T L f),
    of_ring_hom_lem_63 hG T hT L f⟩

end AuxNs6572

end
