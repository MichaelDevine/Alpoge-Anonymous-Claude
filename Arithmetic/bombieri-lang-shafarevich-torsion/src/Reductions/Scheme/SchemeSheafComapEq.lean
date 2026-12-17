import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafComapEq8
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_50 {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem sheaf_of_scheme_lem_6 (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 (⊤ : X.IdealSheafData)).mp rfl
  rw [eq_of_scheme_sheaf_lem_50] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem eq_of_scheme_sheaf_lem_201 {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : schemeSheafDef_75 σ J = ⊤) : J = ⊤ := by
  have aux_sym_5181 : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← eq_of_scheme_sheaf_lem_244]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, aux_sym_5181])
  have aux_sym_5944 : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (sheaf_of_scheme_lem_6 X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10, eq_of_scheme_sheaf_lem_50,
    Set.range_eq_empty_iff]
  exact aux_sym_5944

private theorem aux_eq_lem_2426 (T : AuxNs6492.{u}) (h : T.boundary = []) :
    (AuxNs2495.aux_decl_30 T).boundary = [] := by
  unfold AuxNs2495.aux_decl_30
  simp [h]

private theorem aux_lem_4353 (T : AuxNs6492.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535) (h : T.mult = 1) :
    T.auxDef_9185 hft := by
  unfold AuxNs6492.auxDef_9185
  simp only [h]
  apply of_sheaf_lem_15

private theorem aux_lem_21527 {S₁ S₂ : AuxNs6492.{u}} (h : S₁ = S₂)
    (L : AuxNs588.{u}) : HEq (L S₁).toAuxStruct71 (L S₂).toAuxStruct71 := by
  cases h
  rfl

namespace AuxNs2242

theorem of_scheme_sheaf_lem_94
    (hinv : SchemeSheafListStruct6.{u}) (P Q : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (L L' : AuxNs588.{u})
    (h_step_14244 : AuxNs2545 hinv P A)
    (h_step_14705 : SchemeSheafRingHomStruct4 hinv P A L)
    (aux_sym_2075 : ∀ j : ℕ, AuxNs6162 P j (A j) L)
    (aux_sym_8976 : AuxStruct255 Q L L')
    (h_step_36269 : ∀ a b : ℕ, a < b → P b → Q a)
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hP : P T.dim) (h_step_26621 : T.auxDef_7325)
    (h_step_19076 : T.boundary = []) (h_step_5457 : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.aux_sym_535 = q)
    (aux_sym_4595 : schemeSheafDef_14 T.aux_sym_535 (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (h_step_38308 : (T.subst Y q J []).AuxNs91)
    (h_step_23930 : (T.subst Y q J []).dim < T.dim)
    (h_step_20970 : T.ideal = schemeSheafDef_75 e J) :
    AuxNs6746 e (L (T.subst Y q J [])).toAuxStruct71
      (auxDef_12531 hinv A T).toAuxStruct71 := by
  have h_step_53778 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) :=
    (AuxNs6492.aux_iff_lem_225 T).mp h_step_26621
  have h_step_33706 : Q (T.subst Y q J []).dim := h_step_36269 _ _ h_step_23930 hP
  by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
  · have hlen0 : (auxDef_12531 hinv A T).length = 0 :=
      aux_eq_zero_lem_1807 hinv P A T aux_sym_6589 hP h_step_53778 hemp
    have h1 : aux_sym_2398 T.ideal 1 = ∅ := by
      rw [← h_step_5457]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ aux_sym_2398 T.ideal 1 := (iff_of_sheaf_lem_5 T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 T.ideal).mpr hsupp
    have h_step_47075 : J = ⊤ := by
      refine eq_of_scheme_sheaf_lem_201 e J ?_
      rw [← h_step_20970]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine aux_sym_8976.fld_2097 (T.subst Y q J []) h_step_38308 h_step_33706 ?_
      rw [AuxNs6492.eq_of_scheme_sheaf_lem_15, AuxNs6492.eq_of_scheme_sheaf_lem_301, h_step_47075, h_step_5457]
      exact sheaf_eq_lem_8 1 le_rfl
    exact AuxNs6746.of_scheme_lem_160 e _ _ hS hlen0
  · have aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : AuxNs327 P T := ⟨hP, h_step_53778, aux_sym_8036, aux_sym_6589⟩
    have h_step_8873 : AuxNs327 P (AuxNs2495.aux_decl_30 T) := hH.aux_decl_30 h_step_14705
    have h_step_43592 : (AuxNs2495.aux_decl_30 T).boundary = [] := aux_eq_lem_2426 T h_step_19076
    have h_step_50624 : (AuxNs2495.aux_decl_30 T).mult = 1 := h_step_5457
    have h_step_36126 : e ≫ (AuxNs2495.aux_decl_30 T).aux_sym_535 = q := hq
    have h_step_40895 : schemeSheafDef_14 (AuxNs2495.aux_decl_30 T).aux_sym_535 (Scheme.Hom.ker e) := aux_sym_4595
    have h_step_42936 : ((AuxNs2495.aux_decl_30 T).subst Y q J []).AuxNs91 := h_step_38308
    have h_step_4746 : (AuxNs2495.aux_decl_30 T).ideal = schemeSheafDef_75 e J := h_step_20970
    have hci : @IsClosedImmersion Y (AuxNs2495.aux_decl_30 T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have h_step_35776 : AuxNs1146 (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_8873.valid)
        (auxDef_524 hinv A (AuxNs2495.aux_decl_30 T) h_step_8873.valid).auxDef_203
        (A 0 ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71 :=
      h_step_14244.aux_sym_10294 (AuxNs2495.aux_decl_30 T) h_step_8873 h_step_43592 h_step_50624 Y q e h_step_36126 h_step_40895 J h_step_42936 h_step_4746
    obtain ⟨d, hm, hpb, h_step_7688⟩ := aux_exists_lem_171 hinv P A L h_step_14244 h_step_14705 T hH
    have aux_sym_10493 := h_step_14705.fld_1475 (AuxNs2495.aux_decl_30 T) h_step_8873
    have hsurj := h_step_14705.aux_sym_3461 (AuxNs2495.aux_decl_30 T) h_step_8873
    have hequiv : d.auxDef_203.AuxNs202
        (A 0 ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71 :=
      @AuxNs1146.aux_sym_188 _ _ _ aux_sym_10493 hsurj _ _ _ _ hpb h_step_35776 (AuxStruct71.of_scheme_lem_83 _)
    have h_step_41439 : (auxDef_12531 hinv A T).toAuxStruct71 = d.auxDef_203 := by
      rw [h_step_7688, ← AuxNs3509.aux_lem_24787 T d hm]
      exact AuxNs3509.aux_eq_lem_4936 T d hm
    have h_step_37014 :
        (A 0 ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71.AuxNs202
          (auxDef_12531 hinv A T).toAuxStruct71 := by
      rw [h_step_41439]
      exact hequiv.symm
    have h_step_20276 : (schemeDef_78 e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      scheme_eq_lem_51 e
    have h_step_8136 : AlgebraicGeometry.Smooth ((schemeDef_78 e).inv) := inferInstance
    have h_step_34754 : AlgebraicGeometry.Surjective ((schemeDef_78 e).inv) := inferInstance
    have h_step_43466 := h_step_14705.fld_2960 T aux_sym_6589 Y q e hq J h_step_38308 (schemeDef_78 e).inv h_step_20276
    have h_step_10115 : ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).AuxNs91 :=
      h_step_14705.fld_2125 T aux_sym_6589 h_step_19076 Y q e hq aux_sym_4595
    have h_step_37334 : P ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).dim := by
      rw [AuxNs6492.eq_of_sheaf_list_lem_6]
      exact hP
    have h_step_36704 : ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).auxDef_7325 := by
      rw [AuxNs6492.aux_iff_lem_225]
      exact h_step_53778
    have h_step_1499 : AlgebraicGeometry.LocallyOfFiniteType
        ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).aux_sym_535 :=
      h_step_10115.fld_2769
    have h_step_13203 : ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).mult = 1 := by
      rw [AuxNs6492.eq_of_sheaf_list_lem_26]
      exact h_step_50624
    have h_step_33139 : ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).auxDef_9185 h_step_1499 :=
      aux_lem_4353 _ h_step_1499 h_step_13203
    have h_step_29786 : 0 < ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]).boundary.length := by
      rw [AuxNs6492.eq_of_sheaf_list_lem_34]
      exact Nat.zero_lt_one
    have h_step_3844 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).AuxNs91 := h_step_43466.1
    have h_step_24856 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).dim < T.dim := by
      rw [h_step_43466.2]
      exact h_step_23930
    have h_step_25082 : T.ideal
        = schemeSheafDef_75 (Scheme.Hom.ker e).subschemeι
            (schemeSheafDef_75 (schemeDef_78 e).inv J) := by
      have h1 := comap_eq_of_scheme_sheaf_lem_150 (schemeDef_78 e).inv
        (Scheme.Hom.ker e).subschemeι (schemeSheafDef_75 (schemeDef_78 e).inv J)
      rw [comap_eq_of_scheme_sheaf_lem_82, h_step_20276] at h1
      rw [h_step_20970]
      exact h1
    have h_step_16690 : AuxNs6746 (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
            (schemeSheafDef_75 (schemeDef_78 e).inv J) [])).toAuxStruct71
        (A 0 ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71 :=
      (aux_sym_2075 0).pushforward ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e]) h_step_10115
        h_step_37334 h_step_36704 h_step_33139 h_step_29786 h_step_13203 (schemeSheafDef_75 (schemeDef_78 e).inv J) h_step_3844 h_step_24856 h_step_25082
    have h_step_44 : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).dim := h_step_36269 _ _ h_step_24856 hP
    have h_step_16333 : (schemeDef_78 e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_535 = q := by
      have h0 : (schemeDef_78 e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535) = q := by
        rw [← Category.assoc, h_step_20276]
        exact hq
      exact h0
    have h_step_45012 : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_1880 Y q
          (schemeDef_78 e).inv).aux_sym_5079 []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((schemeSheafDef_75 (schemeDef_78 e).inv J).comap (schemeDef_78 e).inv) []
        = T.subst Y q J []
      rw [comap_eq_of_scheme_sheaf_lem_82]
    have hbe : AuxNs6492.AuxNs1775
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
          (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_1880 Y q
            (schemeDef_78 e).inv).boundary [] :=
      AuxNs6492.AuxNs1775.aux_sym_169 []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_1880 Y q
          (schemeDef_78 e).inv).aux_sym_5079 []).AuxNs91 := by
      rw [h_step_45012]
      exact h_step_38308
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_1880 Y q
          (schemeDef_78 e).inv).aux_sym_5079 []).dim := by
      rw [h_step_45012]
      exact h_step_33706
    have hstrict := @AuxStruct255.fld_1639 Q L L' aux_sym_8976
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []) h_step_3844 h_step_44 Y q ((schemeDef_78 e).inv)
      h_step_8136 h_step_34754 h_step_16333 [] hbe hvalid' hQ'
    have h_step_5667 : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
        (schemeSheafDef_75 (schemeDef_78 e).inv J) []).aux_sym_1880 Y q
          (schemeDef_78 e).inv).aux_sym_5079 [])).toAuxStruct71
        = (L (T.subst Y q J [])).toAuxStruct71 :=
      eq_of_heq (aux_lem_21527 h_step_45012 L)
    have h_step_38692 : AuxNs1146 ((schemeDef_78 e).inv)
        (L (T.subst Y q J [])).toAuxStruct71
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.aux_sym_535)
            (schemeSheafDef_75 (schemeDef_78 e).inv J) [])).toAuxStruct71 := by
      rw [← h_step_5667]
      exact hstrict
    have h_step_3090 : AuxNs6746 e (L (T.subst Y q J [])).toAuxStruct71
        (A 0 ((AuxNs2495.aux_decl_30 T).aux_sym_5079 [Scheme.Hom.ker e])).toAuxStruct71 :=
      AuxNs6746.of_scheme_lem_190 (schemeDef_78 e).inv (Scheme.Hom.ker e).subschemeι e
        h_step_20276.symm h_step_38692 h_step_16690
    exact AuxNs6746.aux_lem_132 e h_step_3090 h_step_37014

end AuxNs2242

end AuxNs6572
