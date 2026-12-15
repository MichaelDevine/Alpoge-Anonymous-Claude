import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936.SchemesCurvesNs368

noncomputable def idealSchemeDef_98 : idealSchemeDef_52.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem ideal_scheme_eq_lem_12 (X : Scheme.{u}) (T : Closeds ↥X) :
    idealSchemeDef_98 X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def IdealSchemeStruct54 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    IsIdealSchemePropPred2 (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      idealIdealDef_62 (idealSchemeDef_98 D.subscheme T) y = 1

def IsIdealSuppSchemeSubsetPred : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    IsIdealSchemeIdealIffPred2 N (idealSchemeDef_98 W T) ((H.subschemeι ≫ U.ι).base x) →
    IsIdealSchemeIdealIffPred2 ((N.comap U.ι).comap H.subschemeι) (idealSchemeDef_98 H.subscheme S) x

def IsSchemeEqPred4 : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (idealSchemeDef_98 W T).comap V.ι = idealSchemeDef_98 V.toScheme S

def IsIdealSchemeLePred : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    IsIdealSchemeIdealIffPred2 I J x → idealIdealDef_62 I x = idealIdealDef_62 J x

private theorem schemes_curves_eq_of_ideal_scheme_lem_206 {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (h_zmod_eq_hyp_14 : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, h_zmod_eq_hyp_14]

theorem schemes_curves_prop_of_ideal_scheme_lem_94 (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : IsIdealSchemeIdealIffPred2 I J (V.ι.base y)) :
    IsIdealSchemeIdealIffPred2 (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, h_zmod_eq_hyp_14⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 I J (V.ι.base y)).mp h
  refine (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, h_zmod_eq_hyp_14]

theorem schemes_curves_eq_of_ideal_scheme_lem_746 (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    idealIdealDef_62 (I.comap V.ι) y = idealIdealDef_62 I (V.ι.base y) :=
  SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_672 V.ι I y

theorem schemes_curves_eq_lem_2700 : IsIdealSchemeLePred.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, h_zmod_eq_hyp_14⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← schemes_curves_eq_of_ideal_scheme_lem_746 W U I y, ← schemes_curves_eq_of_ideal_scheme_lem_746 W U J y, h_zmod_eq_hyp_14]

theorem schemes_curves_prop_lem_830
    (h1 : IdealSchemeStruct54.{u}) (h2 : IsIdealSuppSchemeSubsetPred.{u})
    (h3 : IsSchemeEqPred4.{u}) (h4 : IsIdealSchemeLePred.{u}) :
    IdealSchemeStruct22 idealSchemeDef_98.{u} :=
  { ideal_scheme_fld_10 := schemes_curves_prop_of_ideal_scheme_lem_94
    ideal_scheme_fld_8 := by
      intro W I J K x hIJ hJK
      obtain ⟨PolynomialRingsNs994, hx1, e1⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 I J x).mp hIJ
      obtain ⟨PolynomialRingsNs2000, hx2, e2⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 J K x).mp hJK
      exact (schemes_curves_mem_of_ideal_scheme_lem_52 I K x).mpr
        ⟨PolynomialRingsNs994 ⊓ PolynomialRingsNs2000, ⟨hx1, hx2⟩,
          (schemes_curves_eq_of_ideal_scheme_lem_206 inf_le_left e1).trans (schemes_curves_eq_of_ideal_scheme_lem_206 inf_le_right e2)⟩
    schemes_curves_eq_of_ideal_lem_502 := fun W X f I J => Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502 I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    ideal_scheme_fld := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    scheme_fld_26 := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    scheme_fld_12 := fun W U => U.2
    schemes_curves_eq_of_ideal_scheme_lem_772 := schemes_curves_eq_of_ideal_scheme_lem_746
    ideal_scheme_fld_6 := h4
    scheme_fld_18 := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    ideal_scheme_fld_2 := fun W I h => (supp_iff_of_ideal_scheme_lem I).mp h
    scheme_fld_30 := fun W T => by simp [idealSchemeDef_98]
    top_mul := fun W I => by simp
    ideal_scheme_fld_4 := h2
    scheme_fld_28 := h3 }

theorem schemes_curves_prop_lem_1626
    (h1 : IdealSchemeStruct54.{u}) (h2 : IsIdealSuppSchemeSubsetPred.{u})
    (h3 : IsSchemeEqPred4.{u}) :
    IdealSchemeStruct22 idealSchemeDef_98.{u} :=
  schemes_curves_prop_lem_830 h1 h2 h3 schemes_curves_eq_lem_2700

end SchemesCurvesNs936.SchemesCurvesNs368
