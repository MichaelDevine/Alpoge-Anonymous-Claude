import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace SchemesCurvesNs936.SchemesCurvesNs174

variable {X : Scheme.{u}}

theorem schemes_curves_eq_lem_2892 (s : SchemesCurvesNs174 X) {i i' : ℕ} (h : i ≤ i') :
    s.ideal_prime_eq_zero_lem h = s.tower.map (homOfLE h).op := rfl

theorem schemes_curves_eq_lem_2442 (s : SchemesCurvesNs174 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.ideal_prime_eq_zero_lem hjl ≫ s.ideal_prime_eq_zero_lem hij = s.ideal_prime_eq_zero_lem (hij.trans hjl) :=
  (s.tower.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem schemes_curves_eq_lem_2952 (s : SchemesCurvesNs174 X) {i : ℕ} (h : i ≤ i) : s.ideal_prime_eq_zero_lem h = 𝟙 (s.IsAbsEqPred4 i) := by
  rw [schemes_curves_eq_lem_2892, show (homOfLE h).op = 𝟙 (op i) from rfl, s.tower.map_id]

theorem schemes_curves_eq_lem_2434 (s : SchemesCurvesNs174 X) (i : ℕ) :
    s.schemesCurvesDef_78 i = s.ideal_prime_eq_zero_lem (Nat.le_succ i) := rfl

theorem schemes_curves_prop_lem_1402 (s : SchemesCurvesNs174 X) (i : ℕ) (h : i < s.length) :
    SchemesCurvesNs742 (s.schemesCurvesDef_78 i) (s.center i) := s.prop_fld_1030 i h

theorem schemes_curves_eq_lem_2214 (s : SchemesCurvesNs174 X) (i : ℕ) :
    s.schemesCurvesDef_52 i = s.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem schemes_curves_eq_lem_120 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_52 0 = s.isoZero.hom := by
  rw [schemes_curves_eq_lem_2214, s.schemes_curves_eq_lem_2952, Category.id_comp]

theorem schemes_curves_eq_lem_3602 (s : SchemesCurvesNs174 X) (i : ℕ) :
    s.schemesCurvesDef_52 (i + 1) = s.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_52 i := by
  rw [schemes_curves_eq_lem_2434]
  exact (s.schemes_curves_eq_lem_1100 (Nat.le_succ i)).symm

theorem scheme_le_lem_6 (s : SchemesCurvesNs174 X) : s.schemesCurvesDef_12 = s.schemesCurvesDef_52 s.length := rfl

theorem schemes_curves_eq_of_scheme_lem_6 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_2 φ h ≫ pullback.fst φ (s.schemesCurvesDef_52 i) = pullback.fst φ (s.schemesCurvesDef_52 i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem schemes_curves_eq_of_scheme_lem_4 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_2 φ h ≫ pullback.snd φ (s.schemesCurvesDef_52 i)
      = pullback.snd φ (s.schemesCurvesDef_52 i') ≫ s.ideal_prime_eq_zero_lem h :=
  pullback.lift_snd _ _ _

end SchemesCurvesNs936.SchemesCurvesNs174
