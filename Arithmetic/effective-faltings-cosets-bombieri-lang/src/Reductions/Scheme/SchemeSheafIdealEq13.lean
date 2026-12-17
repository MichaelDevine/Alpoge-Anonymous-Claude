import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeIUnionEq
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList48
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572.SchemeSheafNs28

private theorem ideal_i_inf_eq_of_ring_hom_lem {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem scheme_bijective_lem_3 {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem i_inf_eq_of_scheme_sheaf_lem {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem i_inf_eq_lem {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    scheme_bijective_lem_3 f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    i_inf_eq_of_scheme_sheaf_lem J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    i_inf_eq_of_scheme_sheaf_lem (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, ideal_i_inf_eq_of_ring_hom_lem _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem comap_eq_of_scheme_sheaf_lem_217 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact AuxNs6572.comap_eq_of_scheme_sheaf_lem_60 I f

theorem comap_eq_of_scheme_sheaf_lem_168 {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine AuxNs6572.comap_eq_of_scheme_sheaf_lem_177 f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)

instance h_step_9605 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    IsClosedImmersion (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) :=
  AuxNs6572.aux_lem_25221
    (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx => SchemeSheafNs24.schemeDef_264 T aux_sym_6589 j) i

theorem aux_lem_13971 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    IsClosedImmersion (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) :=
  h_step_9605 T aux_sym_6589 i

theorem aux_lem_22911 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    QuasiCompact (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) :=
  AuxNs6572.aux_lem_26080
    (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx => SchemeSheafNs24.schemeDef_264 T aux_sym_6589 j) i

instance h_step_23210 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    QuasiCompact (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) :=
  aux_lem_22911 T aux_sym_6589 i

theorem aux_ne_lem_207 {i j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx} (hij : i ≠ j)
    (x : ↥(SchemeSheafNs24.schemeDef_264 T aux_sym_6589 i)) (y : ↥(SchemeSheafNs24.schemeDef_264 T aux_sym_6589 j)) :
    (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i).base x ≠ (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 j).base y := by
  exact AuxNs6572.aux_ne_lem_147
    (fun k : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx => SchemeSheafNs24.schemeDef_264 T aux_sym_6589 k) hij x y

theorem comap_lem_35 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    ((((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i).subschemeι ≫
        SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i).ker).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
      (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i := by
  exact comap_eq_of_scheme_sheaf_lem_217 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) _

theorem comap_eq_lem_43 {i j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx} (hij : i ≠ j) :
    ((((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 j).subschemeι ≫
        SchemeSheafNs24.schemeDef_98 T aux_sym_6589 j).ker).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) = ⊤ := by
  exact comap_eq_of_scheme_sheaf_lem_168 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 j)
    (aux_ne_lem_207 T aux_sym_6589 hij) _

theorem comap_lem_14 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
      (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i := by
  have key : (⨅ j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      (((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 j).subschemeι ≫
        SchemeSheafNs24.schemeDef_98 T aux_sym_6589 j).ker).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
      (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i := by
    rw [i_inf_eq_lem]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (comap_lem_35 T aux_sym_6589 i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (comap_lem_35 T aux_sym_6589 _).symm
    · rw [comap_eq_lem_43 T aux_sym_6589 h.symm]
      exact le_top
  exact key

theorem comap_lem_19 (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    schemeSheafComapDef_13 (X := (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme)
        (AuxNs3509.sheafDef_10 T aux_sym_6589) (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i) =
      ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i).comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv := by
  rw [SchemeSheafNs24.comap_eq_of_sheaf_lem_6 T aux_sym_6589 i (AuxNs3509.sheafDef_10 T aux_sym_6589)]
  exact congrArg
    (fun J : (SchemeSheafNs24.schemeDef_264 T aux_sym_6589 i).IdealSheafData =>
      J.comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv)
    (comap_lem_14 T aux_sym_6589 i)

theorem aux_lem_6403
    [AlgebraicGeometry.LocallyOfFiniteType (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535]
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)) :
    AuxNs4589 (AuxNs3509.auxDef_9862 T aux_sym_6589).base
      (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535 (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal
      (AuxNs3509.auxDef_11811 T) (AuxNs3509.sheafDef_10 T aux_sym_6589) :=
  AuxNs6572.aux_lem_25670 T aux_sym_6589 h_step_52168 (comap_lem_14 T aux_sym_6589)

theorem aux_lem_28936
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (x : ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme) :
    AuxNs6368 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      [AuxNs3509.sheafDef_10 T aux_sym_6589] x :=
  AuxNs6572.of_comap_lem_5 T aux_sym_6589 h_step_52168 (comap_lem_14 T aux_sym_6589) x

theorem aux_lem_32216
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (aux_sym_4595 : schemeSheafDef_14 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      (AuxNs3509.sheafDef_10 T aux_sym_6589)) :
    AuxNs918 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      [AuxNs3509.sheafDef_10 T aux_sym_6589] :=
  AuxNs6572.aux_lem_11991 T aux_sym_6589 h_step_52168 (comap_lem_14 T aux_sym_6589) aux_sym_4595

end AuxNs6572.SchemeSheafNs28

end
