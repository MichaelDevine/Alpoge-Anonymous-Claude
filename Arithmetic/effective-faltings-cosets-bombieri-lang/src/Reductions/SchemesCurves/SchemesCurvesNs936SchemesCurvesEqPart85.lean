import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_560 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : SchemesCurvesNs108 q L) :
    SchemesCurvesNs108 (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_352 q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      SchemesCurvesNs632.convex_measure_le_lem_14 q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti matrix_linear_eq_lem_4026
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti matrix_linear_eq_lem_4026
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [schemes_curves_eq_of_ideal_lem_316, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [schemes_curves_eq_of_ideal_lem_316, hsome i hi' t ht, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620]

namespace SchemesCurvesNs590

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_614 (s : SchemesCurvesNs590 p I m E) :
    s.schemesCurvesDef_454 0 = s.toSchemesCurvesNs174.isoZero.hom ≫ p := by
  rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644, SchemesCurvesNs590.schemes_curves_eq_lem_120]

theorem schemes_curves_eq_lem_268 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    s.schemesCurvesDef_454 (i + 1) = s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.schemesCurvesDef_454 i := by
  have h : s.toSchemesCurvesNs174.schemesCurvesDef_78 i ≫ s.toSchemesCurvesNs174.schemesCurvesDef_52 i
      = s.toSchemesCurvesNs174.schemesCurvesDef_52 (i + 1) := by
    rw [s.toSchemesCurvesNs174.schemes_curves_eq_lem_2434 i]
    exact s.toSchemesCurvesNs174.schemes_curves_eq_lem_1100 (Nat.le_succ i)
  rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644, SchemesCurvesNs590.schemes_curves_eq_lem_2644, ← h, Category.assoc]

theorem schemes_curves_prop_lem_112 (h_step_hyp_61436 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.schemes_curves_eq_lem_40
      exact schemes_curves_prop_of_scheme_lem_420 s.toSchemesCurvesNs174.isoZero.symm
  | succ n ih =>
      have hn : n < s.toSchemesCurvesNs174.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 n) := ih (le_of_lt hn)
      exact schemes_curves_prop_of_ideal_scheme_lem_56 (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn)

end SchemesCurvesNs590

private theorem schemes_curves_le_lem_442 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) :
    ∀ i : ℕ, i ≤ s.toSchemesCurvesNs174.length →
      AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i) ∧ SchemesCurvesNs108 (s.schemesCurvesDef_454 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [SchemesCurvesNs590.schemes_curves_eq_lem_614]
        infer_instance
      · rw [SchemesCurvesNs590.schemes_curves_eq_lem_614, s.boundary_zero]
        exact schemes_curves_eq_of_ideal_scheme_lem_560 T.schemesCurvesDef_52 s.toSchemesCurvesNs174.isoZero T.boundary hT.val_fld_1686
  | succ n ih =>
      intro hn
      have hn' : n < s.toSchemesCurvesNs174.length := hn
      obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_59650⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 n) := polynomial_rings_eq_of_mvpoly_poly_lem_560
      have : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) :=
        SchemesCurvesNs590.schemes_curves_prop_lem_112 h_step_hyp_53988 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)) := inferInstance
      have hπ := s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hn'
      have h_step_hyp_29334 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.center n) (s.boundary n) := by
        rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
        exact s.schemes_curves_subset_lem n hn'
      refine ⟨?_, ?_⟩
      · rw [SchemesCurvesNs590.schemes_curves_eq_lem_268]
        exact schemes_curves_prop_lem_546 h_step_hyp_29334 hπ
      · rw [SchemesCurvesNs590.schemes_curves_eq_lem_268, s.prop_fld_34 n hn']
        exact schemes_curves_prop_of_ideal_scheme_lem_112 (s.schemesCurvesDef_454 n) (s.toSchemesCurvesNs174.schemesCurvesDef_78 n)
          (s.toSchemesCurvesNs174.center n) (s.boundary n) hπ h_step_hyp_59650 h_step_hyp_29334

namespace SchemesCurvesNs590

theorem schemes_curves_prop_lem_730 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i) :=
  (schemes_curves_le_lem_442 h_step_hyp_53988 hT s i hi).1

theorem schemes_curves_le_lem_456 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    SchemesCurvesNs108 (s.schemesCurvesDef_454 i) (s.boundary i) :=
  (schemes_curves_le_lem_442 h_step_hyp_53988 hT s i hi).2

theorem schemes_curves_prop_of_ideal_scheme_lem_550 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.Smooth (s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ T.schemesCurvesDef_52) := by
  rw [← SchemesCurvesNs590.schemes_curves_eq_lem_2644]
  exact schemes_curves_prop_lem_730 h_step_hyp_53988 hT s i hi

theorem schemes_curves_prop_lem_668 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u})
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ)
    (hi : i ≤ s.toSchemesCurvesNs174.length) :
    SchemesCurvesNs108 (s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ T.schemesCurvesDef_52) (s.boundary i) := by
  rw [← SchemesCurvesNs590.schemes_curves_eq_lem_2644]
  exact schemes_curves_le_lem_456 h_step_hyp_53988 hT s i hi

end SchemesCurvesNs590

def IsSchemesCurvesLePred44 : Prop :=
  ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
    schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 i) ≤ T.dim

namespace SchemesCurvesNs932

def artinGaloisDef_40 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toSchemesCurvesNs174.IsAbsEqPred4 i
  schemesCurvesDef_52 := s.schemesCurvesDef_454 i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem schemes_curves_eq_lem_2318 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).base = T.base := rfl

@[simp]
theorem schemes_curves_eq_lem_3638 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).scheme = s.toSchemesCurvesNs174.IsAbsEqPred4 i := rfl

@[simp]
theorem schemes_curves_eq_lem_1128 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).schemesCurvesDef_52 = s.schemesCurvesDef_454 i := rfl

@[simp]
theorem schemes_curves_eq_lem_150 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).ideal = s.ideal i := rfl

@[simp]
theorem schemes_curves_eq_lem_1498 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).mult = T.mult := rfl

@[simp]
theorem schemes_curves_eq_lem_776 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).boundary = s.boundary i := rfl

@[simp]
theorem schemes_curves_eq_lem_1960 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    (T.artinGaloisDef_40 s i).dim = schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 i) := rfl

theorem CoreArithmeticModelNs.artinGaloisDef_40 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (T.artinGaloisDef_40 s i).CoreArithmeticModelNs := by
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_59650⟩ := schemes_curves_le_lem_442 h_step_hyp_53988 hT s i hi
  have : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 i) := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 i) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 h_step_hyp_53988 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i) := inferInstance
  refine
    { charZero := hT.charZero
      val_fld_6262 := ?_
      val_fld_2740 := SchemesCurvesNs590.schemes_curves_le_lem_90 h_step_hyp_53988 hT s i hi
      one_le_mult := hT.one_le_mult
      quasiCompact := ?_
      smooth := polynomial_rings_eq_of_mvpoly_poly_lem_560
      val_fld_1686 := h_step_hyp_59650 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.schemesCurvesDef_454 i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.schemesCurvesDef_454 i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem schemes_curves_le_lem_130 (hdim : IsSchemesCurvesLePred44.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.toSchemesCurvesNs174.length) :
    (T.artinGaloisDef_40 s i).dim ≤ T.dim :=
  hdim T hT s i hi

end SchemesCurvesNs932

end SchemesCurvesNs936

end
