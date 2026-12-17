import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeISup2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2242

variable (hinv : SchemeSheafListStruct6) (A : ℕ → AuxNs588.{u})
variable {P : ℕ → Prop}

theorem aux_eq_lem_13708 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hm : T.mult = 1) :
    AuxNs3509.auxDef_710 T aux_sym_6589 = T.ideal := by
  have := aux_sym_6589.charZero
  have := aux_sym_6589.fld_2769
  have := aux_sym_6589.smooth
  simp only [AuxNs3509.auxDef_710, hm, AuxNs6572.eq_of_scheme_sheaf_lem_143, AuxNs6572.aux_eq_lem_10377,
    AuxNs6572.eq_of_scheme_sheaf_lem_54]

theorem aux_lem_22020 (T : AuxNs6492.{u}) (h : AuxNs327 P T) :
    AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 T h.valid) :=
  AuxNs3509.aux_lem_24739 T h.valid

private theorem aux_le_lem_9238 (htune : AuxStruct39.{u})
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      aux_sym_9990 (AuxNs3509.auxDef_710 T aux_sym_6589) x ≤ ((AuxNs3509.auxDef_11811 T : ℕ) : ℕ∞) := by
  have := aux_sym_6589.charZero
  have := aux_sym_6589.smooth
  have := aux_sym_6589.fld_2769
  have hmax : SheafStruct T.ideal T.mult :=
    ⟨(iff_of_sheaf_lem_2 T.ideal T.mult).mpr h_step_26621, aux_sym_8036⟩
  have h_step_2030 := htune.aux_sym_3536.aux_sym_10154 T.base T.scheme T.aux_sym_535
    T.ideal T.mult aux_sym_6589.one_le_mult hmax (auxDef_11915 T.mult) (aux_le_lem_7100 T.mult)
  have he0 : AuxNs3509.auxDef_710 T aux_sym_6589 = schemeSheafDef_39 T.base T.aux_sym_535 T.ideal T.mult := rfl
  have he : AuxNs3509.auxDef_710 T aux_sym_6589
      = schemeSheafFinsetDef_3 T.base T.aux_sym_535 T.ideal T.mult (auxDef_11915 T.mult) := by
    rw [he0, eq_of_scheme_sheaf_lem_143]
  have hm : AuxNs3509.auxDef_11811 T = auxDef_11915 T.mult := rfl
  intro x
  rw [he, hm]
  exact (iff_of_sheaf_lem_2 _ _).mp h_step_2030 x

theorem aux_surjective_lem_43 (htune : AuxStruct39.{u}) (T : AuxNs6492.{u}) (h : AuxNs327 P T) :
    AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 T h.valid) :=
  AuxNs3509.aux_sym_3461 T h.valid
    (SchemeSheafNs24.aux_exists_lem_262 T h.valid
      (aux_le_lem_9238 htune T h.valid h.aux_sym_10154 h.fld_1585))

theorem AuxNs6761.of_scheme_lem_190 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : AuxNs6761 f) :
    AuxNs6761 (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem AuxNs6761.of_scheme_lem_525 {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : AuxNs6761 g) :
    AuxNs6761 (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem of_scheme_lem_379 {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : AuxNs6761 f') : AuxNs6761 f := by
  subst h
  exact hf

theorem of_scheme_lem_412 {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : AuxNs6761 g) {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (D : AuxNs3524 g t s) (i : ℕ) (hi : i ≤ t.length) :
    AuxNs6761 (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact of_scheme_lem_379 D.aux_eq_lem_6253
      (AuxNs6761.of_scheme_lem_525 t.isoZero.hom (g ≫ s.isoZero.inv)
        (AuxNs6761.of_scheme_lem_190 g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact SchemeSheafNs24.of_scheme_lem_232 (D.pullback n hn) (ih hn.le)

theorem aux_lem_21746 (T : AuxNs6492.{u}) (h : AuxNs327 P T)
    (d : AuxStruct155 T.scheme)
    (D : AuxNs3524 (AuxNs3509.auxDef_11962 T h.valid)
      (auxDef_524 hinv A T h.valid).auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ (auxDef_524 hinv A T h.valid).length) :
    AuxNs6761
      (D.comp i ((auxDef_524 hinv A T h.valid).le_of_scheme_sheaf_lem_31 hi)) :=
  of_scheme_lem_412
    (SchemeSheafNs24.aux_lem_6591 T h.valid) D i
    ((auxDef_524 hinv A T h.valid).le_of_scheme_sheaf_lem_31 hi)

theorem of_scheme_lem_192 (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : AuxStruct155 X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.auxDef_203.auxDef_136 i) :=
    of_scheme_lem_512 d.auxDef_203 i hi'
  rwa [AuxStruct155.aux_eq_lem_8245] at h

theorem aux_le_lem_1109 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (T : AuxNs6492.{u})
    (h : AuxNs327 P T) (d : AuxStruct155 T.scheme)
    (_hd : AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
      (auxDef_524 hinv A T h.valid).auxDef_203 d.auxDef_203) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (auxDef_524 hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((auxDef_524 hinv A T h.valid).obj i) := by
  have := h.valid.fld_2769
  have := h.valid.fld_16
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    of_scheme_lem_429 T.aux_sym_535
  have h_step_52168 := AuxNs3509.aux_lem_25791 T h.valid
    (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154)
  have hvc : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 :=
    h_step_14244.h_step_42130 T h.valid h.aux_sym_10154 h_step_52168
  have := hvc.fld_2769
  have := hvc.fld_16
  have : IsNoetherianRing ↑(CommRingCat.of (AuxNs3509.auxDef_9862 T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (AuxNs3509.auxDef_9862 T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (AuxNs3509.auxDef_9862 T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (AuxNs3509.auxDef_9862 T h.valid).scheme :=
    of_scheme_lem_429 (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535
  constructor
  · intro i hi
    have := of_scheme_lem_192 T.scheme d i hi
    infer_instance
  · intro i hi
    have := of_scheme_lem_192 (AuxNs3509.auxDef_9862 T h.valid).scheme
      (auxDef_524 hinv A T h.valid).toAuxStruct155 i hi
    infer_instance

theorem aux_le_lem_4866 (h_step_14244 : _root_.AuxNs6572.AuxNs2545.{u}) (T : AuxNs6492.{u})
    (aux_sym_6589 : T.AuxNs91) (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.AuxNs274) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.auxDef_136 i)) :
    aux_sym_9990 (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  h_step_14244.aux_le_lem_2157 T aux_sym_6589 h_step_26621 s i hi x

private theorem comap_eq_of_scheme_sheaf_lem_53 {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    schemeSheafDef_75 φ.inv J = J.comap φ.hom := by
  have h1 : (schemeSheafDef_75 φ.inv J).comap φ.inv = J :=
    comap_eq_of_scheme_sheaf_lem_158 φ.inv J
  have h2 : ((schemeSheafDef_75 φ.inv J).comap φ.inv).comap φ.hom = schemeSheafDef_75 φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc schemeSheafDef_75 φ.inv J = ((schemeSheafDef_75 φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem scheme_eq_of_sheaf_lem_8 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.aux_sym_535 = q)
    (J : Y.IdealSheafData) (aux_sym_5952 : (T.subst Y q J []).AuxNs91)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) (schemeSheafDef_75 ε J) []).AuxNs91 ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) (schemeSheafDef_75 ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have h_step_28972 : ε = (schemeDef_78 e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, scheme_eq_lem_51]
  subst h_step_28972
  have h_step_11058 : AlgebraicGeometry.Smooth q := by
    have h := aux_sym_5952.smooth
    rwa [AuxNs6492.eq_of_scheme_sheaf_lem_262] at h
  have h_step_674 : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := aux_sym_5952.fld_2769
    rwa [AuxNs6492.eq_of_scheme_sheaf_lem_262] at h
  have h_step_14748 : AlgebraicGeometry.QuasiCompact q := by
    have h := aux_sym_5952.fld_16
    rwa [AuxNs6492.eq_of_scheme_sheaf_lem_262] at h
  have h_step_52798 : AuxNs2963 J := by
    have h := aux_sym_5952.fld_1223
    rwa [AuxNs6492.eq_of_scheme_sheaf_lem_15] at h
  have h_step_2030 : (Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535
      = (schemeDef_78 e).hom ≫ q := by
    rw [← hq, ← Category.assoc, scheme_eq_lem_87]
  have h_step_27032 : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) := by
    rw [h_step_2030]
    infer_instance
  have h_step_37316 : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) := by
    rw [h_step_2030]
    infer_instance
  have h_step_16976 : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) := by
    rw [h_step_2030]
    infer_instance
  have hnz : AuxNs2963 (schemeSheafDef_75 (schemeDef_78 e).inv J) := by
    rw [comap_eq_of_scheme_sheaf_lem_53 (schemeDef_78 e) J]
    exact comap_of_scheme_sheaf_lem_44 (schemeDef_78 e) J h_step_52798
  have hdim : schemeDef_59 ((Scheme.Hom.ker e).subscheme) = schemeDef_59 Y := by
    rw [eq_of_scheme_lem_418, eq_of_scheme_lem_418,
      aux_eq_lem_15281 (Scheme.homeoOfIso (schemeDef_78 e))]
  exact ⟨⟨aux_sym_6589.charZero, h_step_37316, hnz, aux_sym_6589.one_le_mult, h_step_16976, h_step_27032,
    sheaf_list_of_scheme_lem ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)⟩, hdim⟩

end AuxNs2242

end AuxNs6572

end
