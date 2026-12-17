import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572

namespace AuxNs2242

@[reducible] def auxDef_658 (A : ℕ → AuxNs588.{u}) (T : AuxNs6492.{u}) :
    ∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274 :=
  fun S _ j => A j S

noncomputable def auxDef_12531 (hinv : SchemeSheafListStruct6.{u}) (A : ℕ → AuxNs588.{u}) :
    AuxNs588.{u} :=
  fun T => AuxNs2495.aux_sym_278 hinv T (auxDef_658 A T)

@[simp] theorem aux_eq_lem_4175 (hinv : SchemeSheafListStruct6.{u}) (A : ℕ → AuxNs588.{u})
    (T : AuxNs6492.{u}) :
    auxDef_12531 hinv A T = AuxNs2495.aux_sym_278 hinv T (auxDef_658 A T) := rfl

structure AuxNs327 (P : ℕ → Prop) (T : AuxNs6492.{u}) : Prop where
  fld_1950 : P T.dim
  aux_sym_10154 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)
  fld_1585 : (aux_sym_2398 T.ideal T.mult).Nonempty
  valid : T.AuxNs91

theorem AuxNs327.aux_ne_lem_120 {P : ℕ → Prop} {T : AuxNs6492.{u}} (h : AuxNs327 P T) :
    aux_sym_2398 T.ideal T.mult ≠ ∅ :=
  h.fld_1585.ne_empty

def AuxNs6761 {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev auxDef_524 (hinv : SchemeSheafListStruct6.{u}) (A : ℕ → AuxNs588.{u})
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs3839 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_9862 T aux_sym_6589).mult
      (AuxNs3509.auxDef_9862 T aux_sym_6589).boundary :=
  AuxNs3509.auxDef_5696 T aux_sym_6589 hinv (auxDef_658 A T)

structure AuxNs2545 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) : Prop where
  aux_sym_3232 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
    ∀ i < (auxDef_524 hinv A T h.valid).length,
      (auxDef_524 hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T), T.mult = 1 →
    ∀ i < (auxDef_524 hinv A T h.valid).length,
      AuxNs1066 ((auxDef_524 hinv A T h.valid).auxDef_2183.auxDef_136 i)
        ((auxDef_524 hinv A T h.valid).auxDef_2183.aux_sym_535 i ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
        ((auxDef_524 hinv A T h.valid).auxDef_2183.ideal i) 1
        ((auxDef_524 hinv A T h.valid).auxDef_2183.iUnionDef_4 i)
        ((auxDef_524 hinv A T h.valid).auxDef_2183.center i)
  aux_sym_9318 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
    ∃ d : AuxStruct155 T.scheme,
      AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (auxDef_524 hinv A T h.valid).toAuxStruct155.auxDef_203 d.auxDef_203
  aux_sym_10294 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.aux_sym_535 = q →
      schemeSheafDef_14 T.aux_sym_535 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).AuxNs91 →
      T.ideal = schemeSheafDef_75 e J →
      AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (auxDef_524 hinv A T h.valid).toAuxStruct155.auxDef_203
        (A 0 (T.aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71
  aux_sym_1737 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
    aux_sym_2398 ((auxDef_524 hinv A T h.valid).ideal (auxDef_524 hinv A T h.valid).length)
      (AuxNs3509.auxDef_11811 T) = ∅

structure SchemeSheafRingHomStruct4 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u}) : Prop where
  fld_2868 : schemeSheafListDef_16.{u}
  scheme_fld_26 : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      AuxNs6761 g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      AuxNs1066 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      AuxNs1066 W p N μ Mem Z
  base_change : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      (∀ x : ↥((T.aux_sym_125 L f).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_125 L f).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) →
      AuxNs3978 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (auxDef_12531 hinv A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
        (auxDef_12531 hinv A T).toAuxStruct71
  fld_2766 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.aux_sym_125 L f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 L f).boundary E' →
      ((T.aux_sym_125 L f).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_125 L f).aux_sym_5079 E').dim →
      (∀ x : ↥((T.aux_sym_125 L f).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_125 L f).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) →
      AuxNs1146 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
        (auxDef_12531 hinv A ((T.aux_sym_125 L f).aux_sym_5079 E')).toAuxStruct71
        (auxDef_12531 hinv A T).toAuxStruct71
  fld_525 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T) (d : AuxStruct155 T.scheme)
      (D : AuxNs3524 (AuxNs3509.auxDef_11962 T h.valid)
        (auxDef_524 hinv A T h.valid).auxDef_2183.toAuxStruct71 d.auxDef_203)
      (i : ℕ) (hi : i ≤ (auxDef_524 hinv A T h.valid).length),
      AuxNs6761
        (D.comp i ((auxDef_524 hinv A T h.valid).le_of_scheme_sheaf_lem_31 hi))
  fld_2806 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T) (d : AuxStruct155 T.scheme),
      AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (auxDef_524 hinv A T h.valid).toAuxStruct155.auxDef_203 d.auxDef_203 →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (auxDef_524 hinv A T h.valid).length,
        IsLocallyNoetherian ((auxDef_524 hinv A T h.valid).obj i))
  aux_sym_8225 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T) (d : AuxStruct155 T.scheme),
      AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (auxDef_524 hinv A T h.valid).toAuxStruct155.auxDef_203 d.auxDef_203 →
      d.AuxNs5738 T.aux_sym_535 (AuxNs3509.auxDef_710 T h.valid)
        (AuxNs3509.auxDef_11811 T) T.boundary
  fld_1784 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (d : AuxStruct155 T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.AuxNs5738 T.aux_sym_535 I m (AuxNs2495.aux_decl_30 T).boundary →
      d.AuxNs5738 T.aux_sym_535 I m T.boundary
  order_le : ∀ T : AuxNs6492.{u}, T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toAuxStruct71.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (T.mult : ℕ∞)
  fld_2714 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q g).boundary E' →
      ((T.aux_sym_1880 Y q g).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q g).aux_sym_5079 E').dim →
      (∀ x : ↥((T.aux_sym_1880 Y q g).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_1880 Y q g).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) →
      AuxNs3978 g
        (auxDef_12531 hinv A ((T.aux_sym_1880 Y q g).aux_sym_5079 E')).toAuxStruct71
        (auxDef_12531 hinv A T).toAuxStruct71
  fld_1639 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → P T.dim →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.aux_sym_535 = q →
    ∀ E' : List Y.IdealSheafData,
      AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q g).boundary E' →
      ((T.aux_sym_1880 Y q g).aux_sym_5079 E').AuxNs91 →
      P ((T.aux_sym_1880 Y q g).aux_sym_5079 E').dim →
      (∀ x : ↥((T.aux_sym_1880 Y q g).aux_sym_5079 E').scheme,
        aux_sym_9990 ((T.aux_sym_1880 Y q g).aux_sym_5079 E').ideal x ≤ (T.mult : ℕ∞)) →
      AuxNs1146 g
        (auxDef_12531 hinv A ((T.aux_sym_1880 Y q g).aux_sym_5079 E')).toAuxStruct71
        (auxDef_12531 hinv A T).toAuxStruct71
  fld_1475 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
      AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 T h.valid)
  aux_sym_3461 : ∀ (T : AuxNs6492.{u}) (h : AuxNs327 P T),
      AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 T h.valid)
  fld_2960 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.aux_sym_535 = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).AuxNs91 →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) (schemeSheafDef_75 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).AuxNs91 ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) (schemeSheafDef_75 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  fld_1994 : ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91), T.mult = 1 →
      AuxNs3509.auxDef_710 T aux_sym_6589 = T.ideal
  fld_830 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → (AuxNs2495.aux_decl_30 T).AuxNs91
  fld_2125 : ∀ T : AuxNs6492.{u}, T.AuxNs91 → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.aux_sym_535 = q →
      schemeSheafDef_14 T.aux_sym_535 (Scheme.Hom.ker e) →
      (T.aux_sym_5079 [Scheme.Hom.ker e]).AuxNs91

end AuxNs2242

end AuxNs6572
