import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs590

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_120 (s : SchemesCurvesNs590 p I m E) :
    s.toSchemesCurvesNs174.schemesCurvesDef_52 0 = s.toSchemesCurvesNs174.isoZero.hom := by
  have h0 : s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (le_refl 0) = 𝟙 (s.toSchemesCurvesNs174.IsAbsEqPred4 0) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892]
    have coreArithmeticDef_2274 : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [coreArithmeticDef_2274, CategoryTheory.Functor.map_id]
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, h0, Category.id_comp]

theorem schemes_curves_eq_lem_618 (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1))) :
    (s.toSchemesCurvesNs174.schemesCurvesDef_52 (i + 1)).base x =
      (s.toSchemesCurvesNs174.schemesCurvesDef_52 i).base ((s.toSchemesCurvesNs174.schemesCurvesDef_78 i).base x) := by
  have h : s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.toSchemesCurvesNs174.schemesCurvesDef_52 i =
      s.toSchemesCurvesNs174.schemesCurvesDef_52 (i + 1) := by
    rw [s.toSchemesCurvesNs174.schemes_curves_eq_lem_2434 i]
    exact s.toSchemesCurvesNs174.schemes_curves_eq_lem_1100 (Nat.le_succ i)
  rw [← h]
  rfl

theorem schemes_curves_eq_lem_838 (s : SchemesCurvesNs590 p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1))) :
    (s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (hj.trans (Nat.le_succ i))).base x =
      (s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem hj).base ((s.toSchemesCurvesNs174.schemesCurvesDef_78 i).base x) := by
  have h : s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem hj =
      s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (hj.trans (Nat.le_succ i)) := by
    rw [s.toSchemesCurvesNs174.schemes_curves_eq_lem_2434 i]
    exact s.toSchemesCurvesNs174.schemes_curves_eq_lem_2442 hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem schemes_curves_eq_lem_14 (s : SchemesCurvesNs590 p I m E) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toSchemesCurvesNs174.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.prop_fld_34 n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem schemes_curves_le_lem_182 (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (hi : i < s.toSchemesCurvesNs174.length) :
    (s.ideal i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) ≤ s.ideal (i + 1) := by
  rw [← s.prop_fld_1732 i hi]
  exact fun U => Ideal.mul_le_right

theorem supp_subset_lem_10 (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (hi : i < s.toSchemesCurvesNs174.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)))) ⊆
      ⇑(s.toSchemesCurvesNs174.schemesCurvesDef_78 i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.schemes_curves_le_lem_182 i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem supp_subset_lem_26 (s : SchemesCurvesNs590 p I m E) (i : ℕ)
    (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (((s.ideal i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i))) ⊆
      ⇑(s.toSchemesCurvesNs174.schemesCurvesDef_52 i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, s.schemes_curves_eq_lem_120]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toSchemesCurvesNs174.length := Nat.lt_of_succ_le hi
    have h1 : (s.toSchemesCurvesNs174.schemesCurvesDef_78 n).base x ∈
        ((s.ideal n).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 n)) :=
      s.supp_subset_lem_10 n hn hx
    have h2 : (s.toSchemesCurvesNs174.schemesCurvesDef_52 n).base ((s.toSchemesCurvesNs174.schemesCurvesDef_78 n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toSchemesCurvesNs174.schemesCurvesDef_52 (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.schemes_curves_eq_lem_618 n x]
    exact h2

theorem supp_subset_lem_12 (s : SchemesCurvesNs590 p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toSchemesCurvesNs174.length) :
    (((s.toSchemesCurvesNs174.center i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i))) ⊆
      ⇑(s.toSchemesCurvesNs174.schemesCurvesDef_52 i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ IsIdealAbsIdealIffPred2 (s.ideal i) m := s.prop_fld_1038 i hi hx
  have h2 : x ∈ IsIdealAbsIdealIffPred2 (s.ideal i) 1 :=
    schemes_curves_subset_of_ideal_lem (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i)) :=
    (supp_iff_of_ideal_lem_2 (s.ideal i) x).mp h2
  exact s.supp_subset_lem_26 i (le_of_lt hi) h3

theorem supp_prop_lem_10 (s : SchemesCurvesNs590 p I m E) (hm : 1 ≤ m) :
    s.toSchemesCurvesNs174.IsSuppSchemeLtPred4 ((I.support : Set ↥X)) := by
  intro i hi
  exact s.supp_subset_lem_12 hm i hi

end SchemesCurvesNs590

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_eq_lem_40 {T : SchemesCurvesNs932.{u}} (hV : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := hV.val_fld_6262
  have : AlgebraicGeometry.QuasiCompact T.schemesCurvesDef_52 := hV.quasiCompact
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact schemes_curves_prop_of_scheme_lem_724 T.schemesCurvesDef_52

end SchemesCurvesNs936
