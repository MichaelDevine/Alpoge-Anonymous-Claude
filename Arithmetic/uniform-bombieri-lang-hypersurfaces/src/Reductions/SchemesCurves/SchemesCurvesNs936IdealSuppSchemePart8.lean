import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLe48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart13
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct38
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart15
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs432

theorem ideal_supp_scheme_le_lem_2 : IsIdealSchemeEqPred8.{u} := schemes_curves_eq_lem_1486

theorem ideal_supp_le_of_scheme_lem : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  schemes_curves_eq_lem_1328

theorem schemes_curves_le_lem_408 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.IsAbsEqPred4 i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.IsAbsEqPred4 i) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT s i hi
  infer_instance

theorem scheme_eq_lem_74 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult →
    SchemesCurvesNs350 T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ h_step_hyp_48842
  subst hq
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  refine schemes_curves_prop_of_ideal_lem_64 T.base (f ≫ T.schemesCurvesDef_52) ?_
  intro i hi
  rw [schemes_curves_eq_of_ideal_scheme_lem_64 T.base T.schemesCurvesDef_52 f i T.ideal,
    ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
  exact Scheme.IdealSheafData.comap_mono f (SchemesCurvesNs350.artin_galois_le_of_nat_deg_lem T.base T.schemesCurvesDef_52 h_step_hyp_48842 hi)

theorem schemes_curves_eq_lem_4100 : IdealSchemeStruct38.{u} := by
  intro k _ _ X X₁ p _ _ π Z E IsConvexMeasureExistsPred82 hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = idealIdealDef_22 π Z A μ hπ hA :=
    schemes_curves_eq_of_ideal_lem_38 π Z A μ hπ hA A₁ hA₁
  have key := schemes_curves_prop_of_ideal_scheme_lem_556 k p π Z E IsConvexMeasureExistsPred82 hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [schemes_curves_eq_of_ideal_lem_392]
  rw [hct]
  exact key

theorem schemes_curves_le_lem_396 : IdealSchemeStruct44.{u} :=
  schemes_curves_prop_lem_142 schemes_curves_eq_lem_4100

theorem schemes_curves_mem_lem_74 :
    ∀ (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.IsAbsEqPred4 i),
      x ∈ IsIdealAbsIdealIffPred2 (s.ideal i) T.mult →
      (s.schemesCurvesDef_52 i).base x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, schemes_curves_eq_of_ideal_scheme_lem_108] at hx
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.schemesCurvesDef_78 n).base x ∈ IsIdealAbsIdealIffPred2 (s.ideal n) T.mult :=
        SchemesCurvesNs22.schemes_curves_subset_of_ideal_supp_lem_2 (s.schemesCurvesDef_78 n) (s.center n)
          (s.schemes_curves_prop_lem_1402 n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.prop_fld_1732 n hn') (s.prop_fld_1038 n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [SchemesCurvesNs590.schemes_curves_eq_lem_618]
      exact h2

theorem supp_mem_lem_56 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ),
    i < s.length → ∀ x : ↥(s.IsAbsEqPred4 i),
      x ∈ (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))) →
      (s.schemesCurvesDef_52 i).base x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  intro T hT s i hi x hx
  exact schemes_curves_mem_lem_74 T s i (le_of_lt hi) x (s.prop_fld_1038 i hi hx)

theorem schemes_curves_eq_lem_1760 : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X), SchemesCurvesNs566 φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.IsAbsEqPred4 i))),
      (s.schemesCurvesDef_52 i).base x ∈ Set.range φ.base) →
    SchemesCurvesNs138 φ s' s := by
  intro X' X φ s' s hpb coeff_ne_zero_of_val_lem h_step_hyp_5486
  exact hpb.schemes_curves_eq_lem_1760 (supp_lt_of_scheme_lem φ s coeff_ne_zero_of_val_lem h_step_hyp_5486)

end SchemesCurvesNs432

end SchemesCurvesNs936

end
