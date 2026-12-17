import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComapEq6
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafList52
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList48
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafComapDef_8 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    AuxNs4589 k p A μ H →
      AuxNs4589 k (q ≫ p) (A.comap q) μ (H.comap q)

namespace SchemeSheafNs5

private theorem of_scheme_lem_96 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem of_scheme_lem_16 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem of_scheme_lem_46 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem sheaf_list_eq_of_scheme_lem_7 {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem of_sheaf_lem_37 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (rc : (S : AuxNs6492.{u}) → S.dim ≤ T.dim → ℕ → S.AuxNs274)
    {S₁ S₂ : AuxNs6492.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (AuxNs2495.sheafDef_7 hinv T rc S₁ H₁).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T rc S₂ H₂).auxDef_2183.toAuxStruct71 := by
  subst hS
  have h_step_12015 : H₁ = H₂ := eq_of_heq hH
  subst h_step_12015
  rfl

private theorem sheaf_list_of_scheme_lem_2 (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (S' : AuxNs6492.{u})
    (hV : S'.AuxNs91) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.aux_sym_535)) :
    AuxNs918 (f ≫ S'.aux_sym_535)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := aux_sym_7472.scheme_fld_9 S' hV Y (f ≫ S'.aux_sym_535) f rfl
  have hs : (S'.aux_sym_1880 Y (f ≫ S'.aux_sym_535) f).aux_sym_535 = f ≫ S'.aux_sym_535 :=
    AuxNs6492.eq_of_scheme_lem_410 S' Y (f ≫ S'.aux_sym_535) f
  have hb : (S'.aux_sym_1880 Y (f ≫ S'.aux_sym_535) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    AuxNs6492.comap_eq_of_scheme_lem_41 S' Y (f ≫ S'.aux_sym_535) f
  have h_step_52795 := hpb.aux_sym_2968
  rw [hs, hb] at h_step_52795
  exact h_step_52795

private theorem of_scheme_sheaf_lem_119 (h_step_14244 : AuxNs2545.{u})
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (aux_sym_2239 : SchemeSheafNs17.schemeSheafDef_17.{u}) (h_step_22162 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) (h_step_52900 : S.AuxNs91)
    (h_step_45050 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_14554 : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (h_step_26378 : AlgebraicGeometry.Smooth q) (h_step_21176 : AlgebraicGeometry.Flat q)
    (h_step_52870 : AlgebraicGeometry.Surjective q) (h_step_4560 : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.aux_sym_535)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.aux_sym_535)]
    (H' : X'.IdealSheafData)
    (h_step_29033 : AuxNs4589 S.base (q ≫ S.aux_sym_535) (S.ideal.comap q) S.mult H')
    (h_step_787 : AuxNs918 (q ≫ S.aux_sym_535) [H']) :
    AuxNs1146 q
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
        (AuxNs1396.schemeDef_183 S q) H').auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 := by
  have := h_step_26378
  have := h_step_21176
  have := h_step_52870
  have := h_step_4560
  have h_step_44574 : AlgebraicGeometry.IsNoetherian S.scheme := h_step_52900.aux_lem_606
  have h_step_29747 : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (AuxNs1396.schemeDef_183 S q).AuxNs91 :=
    aux_sym_7472.scheme_fld_9 S h_step_52900 X' (q ≫ S.aux_sym_535) q rfl
  have h_step_302 : (AuxNs1396.schemeDef_183 S q).dim ≤ T.dim :=
    le_trans (aux_sym_7472.aux_sym_6173 X' S.scheme q h_step_52900.aux_lt_lem_893) h_step_14554
  refine SchemeSheafNs17.of_scheme_sheaf_lem_236 h_step_14244 aux_sym_7472 aux_sym_2239 h_step_22162 hinv P hmono A B hspec T h_step_44540
    S h_step_52900 h_step_45050 h_step_14554 H hH h_step_36233 q hV' h_step_302 H' ?_ ?_
  · intro _inst
    exact h_step_29033
  · exact h_step_787

private theorem exists_of_scheme_sheaf_lem (h_step_14244 : AuxNs2545.{u})
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (aux_sym_2239 : SchemeSheafNs17.schemeSheafDef_17.{u}) (h_step_22162 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) (h_step_52900 : S.AuxNs91)
    (h_step_45050 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_14554 : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (h_step_18066 : AlgebraicGeometry.Etale g) (h_step_2546 : AlgebraicGeometry.Smooth g)
    (h_step_25564 : AlgebraicGeometry.Flat g) (h_step_42675 : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.aux_sym_535 = g ≫ φ)
    (h_step_11876 : T.scheme.IdealSheafData) (hgi : S.ideal = h_step_11876.comap g)
    (h_step_49336 : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) h_step_49336)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H]) :
    ∃ d : AuxStruct155 T.scheme,
      AuxNs1146 g
        (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71
        d.auxDef_203 := by
  classical
  have := h_step_52900.charZero
  have := h_step_52900.smooth
  have := h_step_52900.fld_2769
  have := h_step_52900.fld_16
  have := h_step_18066
  have := h_step_2546
  have := h_step_25564
  have := h_step_42675
  have h_step_44574 : AlgebraicGeometry.IsNoetherian S.scheme := h_step_52900.aux_lem_606
  have h_step_297 : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have h_step_30579 : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_step_1150 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.aux_sym_535 = b ≫ S.aux_sym_535 := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have h_step_6810 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : h_step_11876.comap (a ≫ g) = h_step_11876.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have h_step_55604 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact sheaf_list_eq_of_scheme_lem_7 a b g hab h_step_49336
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      AuxNs1396.schemeDef_183 S a = AuxNs1396.schemeDef_183 S b := by
    intro W a b hab
    simp only [AuxNs1396.schemeDef_183, AuxNs6492.aux_sym_1880]
    rw [h_step_1150 W a b hab, h_step_6810 W a b hab, h_step_55604 W a b hab]
  have h_step_29638 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    of_scheme_lem_96 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_8845 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    of_scheme_lem_16 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_40083 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    of_scheme_lem_96 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_3345 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    of_scheme_lem_16 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_22338 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    of_scheme_lem_96 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_28021 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    of_scheme_lem_16 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_44560 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    of_scheme_lem_96 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_37374 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    of_scheme_lem_16 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_step_8187 : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    of_scheme_lem_96 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_step_21208 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    of_scheme_lem_16 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_step_12981 : AlgebraicGeometry.Smooth (pullback.fst g g) := h_step_40083
  have h_step_2359 : AlgebraicGeometry.Smooth (pullback.snd g g) := h_step_3345
  have h_step_35849 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.aux_sym_535) :=
    of_scheme_lem_46 (pullback.fst g g) S.aux_sym_535
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_step_32910 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.aux_sym_535) :=
    of_scheme_lem_46 (pullback.snd g g) S.aux_sym_535
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_step_35922 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.aux_sym_535) :=
    of_scheme_lem_46 (pullback.fst g g) S.aux_sym_535
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_step_4376 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.aux_sym_535) :=
    of_scheme_lem_46 (pullback.snd g g) S.aux_sym_535
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_step_28198 : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have h_step_9727 : pullback.snd g g ≫ S.aux_sym_535 = pullback.fst g g ≫ S.aux_sym_535 :=
    h_step_1150 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_step_28198
  have h_step_30888 : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    h_step_6810 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_step_28198
  have h_step_35456 : AuxNs1396.schemeDef_183 S (pullback.snd g g)
      = AuxNs1396.schemeDef_183 S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) h_step_28198
  have h_step_48662 : AuxNs4589 S.base (pullback.fst g g ≫ S.aux_sym_535)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    h_step_22162 S.base S.scheme S.aux_sym_535 (pullback g g) (pullback.fst g g) S.ideal S.mult
      h_step_52900.one_le_mult H hH
  have h_step_9957 : AuxNs4589 S.base (pullback.snd g g ≫ S.aux_sym_535)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    of_scheme_sheaf_lem_118 S.base h_step_9727.symm h_step_30888.symm rfl h_step_48662
  have h_step_13759 : (S.aux_sym_5079 [H]).AuxNs91 :=
    { charZero := h_step_52900.charZero
      fld_2769 := h_step_52900.fld_2769
      fld_1223 := h_step_52900.fld_1223
      one_le_mult := h_step_52900.one_le_mult
      fld_16 := h_step_52900.fld_16
      smooth := h_step_52900.smooth
      aux_sym_2968 := h_step_36233 }
  have h_step_18532 : AuxNs918 (pullback.fst g g ≫ S.aux_sym_535) [H.comap (pullback.fst g g)] :=
    sheaf_list_of_scheme_lem_2 aux_sym_7472 (S.aux_sym_5079 [H]) h_step_13759 (pullback.fst g g) h_step_40083 h_step_35849
  have h_step_40035 : AuxNs918 (pullback.snd g g ≫ S.aux_sym_535) [H.comap (pullback.fst g g)] := by
    rw [h_step_9727]
    exact h_step_18532
  have hs1 := of_scheme_sheaf_lem_119 h_step_14244 aux_sym_7472 aux_sym_2239 h_step_22162 hinv P hmono A B hspec T h_step_44540
    S h_step_52900 h_step_45050 h_step_14554 H hH h_step_36233 (pullback.fst g g) h_step_40083 h_step_44560 h_step_22338 h_step_29638
    (H.comap (pullback.fst g g)) h_step_48662 h_step_18532
  have aux_sym_4074 := of_scheme_sheaf_lem_119 h_step_14244 aux_sym_7472 aux_sym_2239 h_step_22162 hinv P hmono A B hspec T h_step_44540
    S h_step_52900 h_step_45050 h_step_14554 H hH h_step_36233 (pullback.snd g g) h_step_3345 h_step_37374 h_step_28021 h_step_8845
    (H.comap (pullback.fst g g)) h_step_9957 h_step_40035
  have hseq : (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
        (AuxNs1396.schemeDef_183 S (pullback.snd g g))
        (H.comap (pullback.fst g g))).auxDef_2183.toAuxStruct71
      = (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
        (AuxNs1396.schemeDef_183 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).auxDef_2183.toAuxStruct71 :=
    eq_of_heq (of_sheaf_lem_37 hinv T (fun S' _ i => A i S') h_step_35456
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have h_step_4906 : AuxNs1146 (pullback.snd g g)
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
        (AuxNs1396.schemeDef_183 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 := by
    rw [← hseq]
    exact aux_sym_4074
  have h_step_1780 : AuxNs1146 (pullback.fst g g)
      ((AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
          S H).auxDef_2183.toAuxStruct71.schemeComapDef_4 (pullback.fst g g))
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 :=
    of_scheme_lem_425 _ _
  have h_step_33146 : AuxNs1146 (pullback.snd g g)
      ((AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
          S H).auxDef_2183.toAuxStruct71.schemeComapDef_4 (pullback.snd g g))
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 :=
    of_scheme_lem_425 _ _
  have e1 := h_step_1780.aux_lem_392 hs1
  have e2 := h_step_33146.aux_lem_392 h_step_4906
  obtain ⟨s, hs⟩ := exists_of_scheme_lem_4 g
    (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71
    (e1.trans e2.symm)
  exact ⟨AuxStruct155.auxDef_8343 s, hs.of_scheme_lem_358 (AuxStruct155.of_scheme_lem_515 s).symm⟩

theorem aux_exists_lem_233
    (h_step_14244 : AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (aux_sym_2239 : SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_22162 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) :
    ∃ d : AuxStruct155 T.scheme,
      AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
        (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).auxDef_203
        d.auxDef_203 := by
  classical
  obtain ⟨d, hd⟩ :=
    exists_of_scheme_sheaf_lem h_step_14244 aux_sym_7472 aux_sym_2239 h_step_22162 hinv P hmono A B hspec
      T h.fld_1950
      (AuxNs3509.auxDef_9862 T h.valid) (AuxNs1715.aux_lem_16126 h_step_14244 P T h)
      (AuxNs1715.aux_le_lem_4753 h_step_14244 P T h)
      (h_step_14244.aux_le_lem_6586 T h.valid)
      (AuxNs3509.auxDef_11962 T h.valid)
      (AuxNs3509.aux_lem_16849 T h.valid)
      (AuxNs3509.aux_lem_11847 T h.valid)
      (AuxNs3509.aux_lem_24739 T h.valid)
      (AuxNs3509.aux_sym_3461 T h.valid (h_step_14244.h_step_53125 T h.valid h.aux_sym_10154))
      T.aux_sym_535 rfl
      (AuxNs3509.auxDef_710 T h.valid) rfl
      T.boundary rfl
      (AuxNs3509.sheafDef_10 T h.valid)
      (by
        intro _inst
        exact AuxNs1715.aux_lem_25670 h_step_14244 P T h)
      (AuxNs1715.aux_lem_11991 h_step_14244 P T h)
  have hcs : AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)
      = AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S')
          (AuxNs3509.auxDef_9862 T h.valid)
          (AuxNs3509.sheafDef_10 T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← AuxNs3839.aux_eq_lem_1731]
  exact hd

end SchemeSheafNs5

end AuxNs6572

end
