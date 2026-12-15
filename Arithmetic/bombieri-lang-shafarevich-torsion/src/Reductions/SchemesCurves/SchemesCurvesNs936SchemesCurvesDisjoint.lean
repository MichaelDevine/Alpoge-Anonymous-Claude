import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936DisjointSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_disjoint_lem_2 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have coeff_ne_zero_of_val_lem : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK coeff_ne_zero_of_val_lem) hxC hxK
  have h_eq_hyp_9704 : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset h_eq_hyp_9704 Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem schemes_curves_subset_of_disjoint_lem {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (schemes_curves_prop_of_disjoint_lem_2 hsep hK).connectedComponent_subset hx

namespace SchemesCurvesNs70

private theorem schemes_curves_prop_lem_1616 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩) :=
    ((schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).mp hV.val_fld_1686).1 _ hmem
  exact ((schemes_curves_iff_of_ideal_scheme_lem_28 _ _).mp hDiv).2

private theorem schemes_curves_prop_lem_1666 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.schemes_curves_eq_lem_40
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem scheme_ne_lem_2 {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem schemes_curves_prop_lem_684 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (j : ℕ) (hj : j < T.boundary.length)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs70.idealDef_124 T j hj = ⊤) :
    SchemesCurvesNs420
      ((SchemesCurvesNs70.idealDef_126 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.val_fld_6262
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    schemes_curves_prop_lem_1616 T hV j hj
  have h_step_hyp_50522 : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    schemes_curves_prop_lem_1666 T hV j hj
  have := h_step_hyp_50522
  have h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 T.ideal T.mult := h_step_hyp_40508
  have hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    supp_eq_lem_30 T.base T.schemesCurvesDef_52 T.ideal T.mult h_step_hyp_48842 hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    schemes_curves_eq_lem_2506 T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hopen := abs_subset_lem_16 T hV j hj
  rw [SchemesCurvesNs70.abs_scheme_subset_lem_2 T j hj hopen] at IsConvexMeasureExistsPred82
  have hI : SchemesCurvesNs70.idealDef_126 T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, supp_iff_of_ideal_scheme_lem]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_subset_hyp_152 : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    fun z hz => h_subset_hyp_152 (schemes_curves_subset_of_disjoint_lem hdisj hC hxC hz)
  exact absurd IsConvexMeasureExistsPred82 (scheme_ne_lem_2 h_step_hyp_50522 _ _ x hxV)

theorem schemes_curves_prop_lem_612 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_44106 : T.IsSchemesCurvesIffPred20) (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (j : ℕ)
    (hj : j < T.boundary.length) (IsConvexMeasureExistsPred82 : SchemesCurvesNs70.idealDef_124 T j hj = ⊤) :
    (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs := by
  have := hV.charZero
  have := hV.smooth
  have := hV.val_fld_6262
  have := hV.quasiCompact
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    schemes_curves_prop_lem_1616 T hV j hj
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_finite_hyp_222 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) := inferInstance
  have h_step_hyp_47574 : SchemesCurvesNs108 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    schemes_curves_eq_of_ideal_scheme_lem_42 T.schemesCurvesDef_52 T.boundary hV.val_fld_1686 j hj
  have supp_coeff_le_of_mvpoly_poly_lem_80 : SchemesCurvesNs70.idealDef_74 T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have h_step_hyp_59650 : SchemesCurvesNs108 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((SchemesCurvesNs70.idealDef_74 T).eraseIdx j))) := by
    rw [supp_coeff_le_of_mvpoly_poly_lem_80, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact h_step_hyp_47574
  exact ⟨hV.charZero, h_finite_hyp_222,
    schemes_curves_prop_lem_684 T hV h_step_hyp_40508 j hj IsConvexMeasureExistsPred82, hV.one_le_mult, hqc, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_59650⟩

end SchemesCurvesNs70

end SchemesCurvesNs936

end
