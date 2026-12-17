import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Submodule.SubmoduleIdealLocalRing
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafContinuous

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572.AuxNs2584

noncomputable def schemeSheafDef_74 : schemeSheafDef_34.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem scheme_sheaf_eq_lem_7 (X : Scheme.{u}) (T : Closeds ↥X) :
    schemeSheafDef_74 X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def schemeSheafDef_71 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    schemeSheafDef_14 (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      aux_sym_9990 (schemeSheafDef_74 D.subscheme T) y = 1

def schemeSheafComapDef_27 : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    schemeSheafComapDef_15 N (schemeSheafDef_74 W T) ((H.subschemeι ≫ U.ι).base x) →
    schemeSheafComapDef_15 ((N.comap U.ι).comap H.subschemeι) (schemeSheafDef_74 H.subscheme S) x

def schemeComapDef_3 : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (schemeSheafDef_74 W T).comap V.ι = schemeSheafDef_74 V.toScheme S

def schemeSheafDef_22 : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    schemeSheafComapDef_15 I J x → aux_sym_9990 I x = aux_sym_9990 J x

private theorem comap_eq_of_scheme_sheaf_lem_40 {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (h_step_12015 : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h_step_12015]

theorem comap_of_scheme_sheaf_lem_22 (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : schemeSheafComapDef_15 I J (V.ι.base y)) :
    schemeSheafComapDef_15 (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, h_step_12015⟩ := (comap_iff_of_scheme_sheaf_lem_9 I J (V.ι.base y)).mp h
  refine (comap_iff_of_scheme_sheaf_lem_9 _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, h_step_12015]

theorem comap_eq_of_scheme_sheaf_lem_147 (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    aux_sym_9990 (I.comap V.ι) y = aux_sym_9990 I (V.ι.base y) :=
  AuxNs6572.comap_eq_of_scheme_sheaf_lem_133 V.ι I y

theorem aux_lem_22216 : schemeSheafDef_22.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, h_step_12015⟩ := (comap_iff_of_scheme_sheaf_lem_9 I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← comap_eq_of_scheme_sheaf_lem_147 W U I y, ← comap_eq_of_scheme_sheaf_lem_147 W U J y, h_step_12015]

theorem aux_lem_17277
    (h1 : schemeSheafDef_71.{u}) (h2 : schemeSheafComapDef_27.{u})
    (h3 : schemeComapDef_3.{u}) (h4 : schemeSheafDef_22.{u}) :
    SchemeSheafComapStruct3 schemeSheafDef_74.{u} :=
  { scheme_sheaf_fld_6 := comap_of_scheme_sheaf_lem_22
    scheme_sheaf_fld_5 := by
      intro W I J K x hIJ hJK
      obtain ⟨aux_sym_4540, hx1, e1⟩ := (comap_iff_of_scheme_sheaf_lem_9 I J x).mp hIJ
      obtain ⟨aux_sym_9513, hx2, e2⟩ := (comap_iff_of_scheme_sheaf_lem_9 J K x).mp hJK
      exact (comap_iff_of_scheme_sheaf_lem_9 I K x).mpr
        ⟨aux_sym_4540 ⊓ aux_sym_9513, ⟨hx1, hx2⟩,
          (comap_eq_of_scheme_sheaf_lem_40 inf_le_left e1).trans (comap_eq_of_scheme_sheaf_lem_40 inf_le_right e2)⟩
    aux_sym_10190 := fun W X f I J => Scheme.IdealSheafData.aux_sym_10190 I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    scheme_sheaf_fld := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    scheme_fld_19 := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    scheme_fld_8 := fun W U => U.2
    aux_sym_7727 := comap_eq_of_scheme_sheaf_lem_147
    scheme_sheaf_fld_4 := h4
    scheme_fld_11 := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    scheme_sheaf_fld_2 := fun W I h => (iff_of_scheme_sheaf_lem I).mp h
    scheme_fld_22 := fun W T => by simp [schemeSheafDef_74]
    top_mul := fun W I => by simp
    scheme_sheaf_fld_3 := h2
    scheme_fld_21 := h3 }

theorem aux_lem_32319
    (h1 : schemeSheafDef_71.{u}) (h2 : schemeSheafComapDef_27.{u})
    (h3 : schemeComapDef_3.{u}) :
    SchemeSheafComapStruct3 schemeSheafDef_74.{u} :=
  aux_lem_17277 h1 h2 h3 aux_lem_22216

end AuxNs6572.AuxNs2584
