import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1362
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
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

namespace SchemesCurvesNs332

private theorem schemes_curves_mem_of_ideal_scheme_lem_42 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesNs590 p I m E) (hm : 1 ≤ m)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (SchemesCurvesNs590.schemesCurvesDef_454 s i))
    (hno : ∀ i, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.IsAbsEqPred4 i))
    (i : ℕ) (hi : i < s.length) (z : s.IsAbsEqPred4 (i + 1))
    (hz : z ∈ IsIdealAbsIdealIffPred2 (s.ideal (i + 1)) m) :
    (s.schemesCurvesDef_78 i) z ∈ IsIdealAbsIdealIffPred2 (s.ideal i) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560 i hi.le
  have := hno (i + 1) hi
  have h_step_hyp_59650 : SchemesCurvesBaseNs2 (SchemesCurvesNs590.schemesCurvesDef_454 s i) (s.center i) (s.boundary i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem i hi
  have h_step_hyp_30152 : (↑(s.center i).support : Set (s.IsAbsEqPred4 i)) ⊆ IsIdealAbsIdealIffPred2 (s.ideal i) n :=
    (s.prop_fld_1038 i hi).trans
      (schemes_curves_subset_of_ideal_lem (s.ideal i) (Nat.le_succ n))
  have hI : s.ideal i ≤ s.center i ^ n :=
    schemes_curves_le_of_ideal_supp_lem_8 (SchemesCurvesNs590.schemesCurvesDef_454 s i) (s.center i) (s.ideal i)
      (s.boundary i) h_step_hyp_59650 n h_step_hyp_30152
  have hpb : SchemesCurvesNs742 (s.schemesCurvesDef_78 i) (s.center i) := s.schemes_curves_prop_lem_1402 i hi
  have key := schemes_curves_subset_of_ideal_scheme_lem_2 k
      (SchemesCurvesNs590.schemesCurvesDef_454 s i) (s.schemesCurvesDef_78 i) (s.center i) (s.boundary i) h_step_hyp_59650 hpb
      (s.ideal i) n hI
  have hmul : idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) ^ n *
      (idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) * s.ideal (i + 1))
      = (s.ideal i).comap (s.schemesCurvesDef_78 i) := by
    rw [← mul_assoc, ← pow_succ]
    exact s.prop_fld_1732 i hi
  have heq := schemes_curves_eq_of_ideal_lem_38 (s.schemesCurvesDef_78 i) (s.center i) (s.ideal i) n hpb hI
      (idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) * s.ideal (i + 1)) hmul
  have hz' : z ∈ IsIdealAbsIdealIffPred2
      (idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) * s.ideal (i + 1)) (n + 1) := by
    rw [schemes_curves_iff_of_ideal_lem_38] at hz ⊢
    exact hz.trans ((self_le_add_left _ _).trans
      (schemes_curves_le_of_ideal_lem_152 (idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i))
        (s.ideal (i + 1)) z))
  rw [heq] at hz'
  exact key hz'

private theorem schemes_curves_mem_lem_102 {T : SchemesCurvesNs932.{u}} (hV : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) :
    ∀ i, i ≤ s.length → ∀ z : s.IsAbsEqPred4 i,
      z ∈ IsIdealAbsIdealIffPred2 (s.ideal i) T.mult → (s.schemesCurvesDef_52 i) z ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
  have := hV.charZero
  intro i
  induction i with
  | zero =>
      intro _ z hz
      rw [schemes_curves_eq_lem_3062 s, SchemesCurvesNs590.schemes_curves_eq_lem_120 s, schemes_curves_eq_of_ideal_scheme_lem_108] at hz
      rw [SchemesCurvesNs590.schemes_curves_eq_lem_120 s]
      exact hz
  | succ i ih =>
      intro hi z hz
      rw [SchemesCurvesNs590.schemes_curves_eq_lem_618]
      refine ih (Nat.le_of_succ_le hi) _ ?_
      exact schemes_curves_mem_of_ideal_scheme_lem_42 s hV.one_le_mult
        (fun j hj => SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hV s j hj)
        (fun j hj => SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s j hj)
        i (Nat.lt_of_succ_le hi) z hz

theorem schemes_curves_ne_of_supp_scheme_lem_10
    {T : SchemesCurvesNs932.{u}} (hV : T.CoreArithmeticModelNs) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    (hempty : (⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult) = ∅) (s : T.ArtinGaloisNs56) :
    ∀ i < s.length, ∀ z : s.IsAbsEqPred4 i, z ∈ (s.center i).support →
      ∀ y : Y, h y ≠ (s.schemesCurvesDef_52 i) z := by
  intro i hi z hz y hy
  have hz' : z ∈ (↑((s.center i).support) : Set (s.IsAbsEqPred4 i)) := hz
  have deriv_card_coeff_prop_lem : z ∈ IsIdealAbsIdealIffPred2 (s.ideal i) T.mult := s.prop_fld_1038 i hi hz'
  have h_step_hyp_6472 := schemes_curves_mem_lem_102 hV s i hi.le z deriv_card_coeff_prop_lem
  rw [← hy] at h_step_hyp_6472
  have hmem : y ∈ (⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult) := h_step_hyp_6472
  rw [hempty] at hmem
  simp at hmem

theorem schemes_curves_prop_of_scheme_lem_528
    {T : SchemesCurvesNs932.{u}} (hV : T.CoreArithmeticModelNs) {Y : Scheme.{u}} (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat h]
    (hempty : (⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult) = ∅) (s : T.ArtinGaloisNs56)
    (B' : SchemesCurvesNs174 Y) (hB' : B'.length = 0) :
    SchemesCurvesNs566 h B' s.toSchemesCurvesNs174 := by
  have h_eq_hyp_9708 := schemes_curves_ne_of_supp_scheme_lem_10 hV h hempty s
  refine (SchemesCurvesNs654.schemesCurvesDef_140
      (SchemesCurvesNs654.suppSchemeDef_4 h (SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174) ?_
        (SchemesCurvesNs430.schemesCurvesDef_538 B') ?_)).schemes_curves_prop_lem_64
  · intro i hi z hz y
    rw [SchemesCurvesNs430.abs_eq_lem_490]
    exact h_eq_hyp_9708 i hi z hz y
  · exact hB'

theorem schemes_curves_prop_of_ideal_scheme_lem_476
    (hres : SchemesCurvesNs810.{u})
    (L : SchemesCurvesNs54.{u}) (j : ℕ) (T : SchemesCurvesNs932.{u})
    (hV : T.CoreArithmeticModelNs) (_hj : j < T.boundary.length)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List Y.IdealSheafData)
    (h_step_hyp_346 : ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs)
    (_hne : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty)
    (hempty : IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult = ∅)
    (B' : SchemesCurvesNs174 Y) (hB' : B'.length = 0) :
    SchemesCurvesNs566 h B' ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174 := by
  have := hV.charZero
  have := hV.smooth
  have hsub : (⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult) ⊆ ∅ := by
    intro y hy
    have hy' : y ∈ IsIdealAbsIdealIffPred2 (T.ideal.comap h) T.mult := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_246 T.base T.schemesCurvesDef_52 h T.ideal T.mult]
      exact hy
    have hy2 : y ∈ IsIdealAbsIdealIffPred2 ((T.schemeDef_36 Y q h).idealDef_138 E').ideal T.mult := hy'
    rw [hempty] at hy2
    exact hy2
  exact schemes_curves_prop_of_scheme_lem_528 hV h (Set.subset_empty_iff.mp hsub)
    ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T) B' hB'

end SchemesCurvesNs332

end SchemesCurvesNs936

end
