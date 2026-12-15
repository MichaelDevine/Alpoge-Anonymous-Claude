import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart44
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs368ClosedIrredStruct
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs368SchemesCurvesLe
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme98
import Reductions.SchemesCurves.SchemesCurvesNs368SchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs368

theorem schemes_curves_eq_lem_1664 : IsSchemeEqPred4.{u} := by
  intro W T U T' hT'
  simp only [ideal_scheme_eq_lem_12]
  exact ideal_scheme_eq_lem_38 U.ι T T' hT'

theorem irred_scheme_mem_lem : IdealSchemeStruct22 (idealSchemeDef_98.{u}) :=
  schemes_curves_prop_lem_1626 schemes_curves_eq_lem_2258 schemes_curves_eq_lem_3694 schemes_curves_eq_lem_1664

private theorem irred_mem_of_scheme_lem_8 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((idealSchemeDef_98 W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), SchemesCurvesNs936.idealIdealDef_62 (idealSchemeDef_98 W T) x = 1 := by
  intro k _ _ W p hp T hirr polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp x hx
  rw [ideal_scheme_eq_lem_12] at polynomial_rings_eq_of_mvpoly_poly_lem_560 ⊢
  exact ideal_scheme_eq_of_irred_lem p hp T hirr polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp x hx

private theorem SchemeStruct60 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem IdealSuppSchemeStruct2 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsIdealSchemePropPred2 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((idealSchemeDef_98 W T).subschemeι ≫ p) →
        Smooth ((idealSchemeDef_98 H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS h_step_hyp_36386 hT
  rw [ideal_scheme_eq_lem_12] at hT ⊢
  exact schemes_curves_prop_of_ideal_supp_lem_66 p U H hH T S hS h_step_hyp_36386 hT

private theorem SchemeStruct78 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((idealSchemeDef_98 W T).subschemeι ≫ p) →
      Smooth ((idealSchemeDef_98 U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [ideal_scheme_eq_lem_12] at hT ⊢
  exact schemes_curves_prop_of_ideal_scheme_lem_164 (U.ι ≫ p)
    (ideal_scheme_eq_lem_38 U.ι T S hS).symm
    (schemes_curves_prop_of_ideal_scheme_lem_386 U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem schemes_curves_prop_lem_1604 : SchemeIrredSchemeStruct (idealSchemeDef_98.{u}) where
  scheme_fld_18 := irred_mem_of_scheme_lem_8
  scheme_fld_4 := SchemeStruct60
  scheme_fld_6 := IdealSuppSchemeStruct2
  scheme_fld_34 := SchemeStruct78

theorem schemes_curves_prop_of_ideal_scheme_lem_174 {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) :
    IsIdealSchemePropPred8 (idealSchemeDef_98.{u}) W p I m Mem Z :=
  schemes_curves_prop_of_ideal_scheme_lem_214 irred_scheme_mem_lem schemes_curves_prop_lem_1604 h

end SchemesCurvesNs368

theorem schemes_curves_eq_lem_1980 (k : Type u) [Field k] : IdealSchemeIdealStruct.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J matrix_eq_zero_lem_168
    have : IsOpenImmersion f := hf
    exact SchemesCurvesNs420.schemes_curves_prop_of_ideal_scheme_lem_424 matrix_eq_zero_lem_168 f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact SchemesCurvesNs368.schemes_curves_prop_of_ideal_scheme_lem_428 f D (idealSchemeDef_10 f D) (schemes_curves_eq_of_ideal_scheme_lem_258 f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact SchemesCurvesNs368.schemes_curves_prop_of_ideal_scheme_lem_188 f p D hD

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_342 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    SchemesCurvesNs542 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.schemes_curves_prop_of_ideal_scheme_lem_424 (schemes_curves_eq_lem_1980 k) f

end SchemesCurvesNs936

end
