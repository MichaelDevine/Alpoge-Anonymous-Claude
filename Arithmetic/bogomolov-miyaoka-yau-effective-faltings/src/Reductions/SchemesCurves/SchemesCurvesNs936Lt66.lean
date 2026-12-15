import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

private theorem val_lt_lem_66 {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : SchemesCurvesNs174 W) (u : SchemesCurvesNs174 V)
    (h1 : SchemesCurvesNs138 (r ≫ pullback.fst g g) u t)
    (h2 : SchemesCurvesNs138 (r ≫ pullback.snd g g) u t) :
    ∃ B : SchemesCurvesNs174 Y, SchemesCurvesNs138 g t B := by
  have hA : SchemesCurvesNs138 (pullback.fst g g) (t.schemeDef_66 (pullback.fst g g)) t :=
    schemes_curves_prop_of_scheme_lem_712 t (pullback.fst g g)
  have hC : SchemesCurvesNs138 (pullback.snd g g) (t.schemeDef_66 (pullback.snd g g)) t :=
    schemes_curves_prop_of_scheme_lem_712 t (pullback.snd g g)
  have h_step_hyp_28524 : SchemesCurvesNs138 r ((t.schemeDef_66 (pullback.fst g g)).schemeDef_66 r)
      (t.schemeDef_66 (pullback.fst g g)) :=
    schemes_curves_prop_of_scheme_lem_712 (t.schemeDef_66 (pullback.fst g g)) r
  have h_mem_hyp_258 : SchemesCurvesNs138 r ((t.schemeDef_66 (pullback.snd g g)).schemeDef_66 r)
      (t.schemeDef_66 (pullback.snd g g)) :=
    schemes_curves_prop_of_scheme_lem_712 (t.schemeDef_66 (pullback.snd g g)) r
  have e1 : u.SchemesCurvesNs26 ((t.schemeDef_66 (pullback.fst g g)).schemeDef_66 r) :=
    h1.convex_measure_mem_lem_14 (h_step_hyp_28524.comp hA)
  have e2 : u.SchemesCurvesNs26 ((t.schemeDef_66 (pullback.snd g g)).schemeDef_66 r) :=
    h2.convex_measure_mem_lem_14 (h_mem_hyp_258.comp hC)
  exact schemes_curves_prop_of_scheme_lem_440 g t
    (SchemesCurvesNs138.core_arithmetic_prop_lem_28 h_step_hyp_28524 h_mem_hyp_258 (e1.symm.trans e2))

private theorem schemes_curves_prop_of_surj_scheme_lem_4 {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : SchemesCurvesNs174 X') (B : SchemesCurvesNs174 X) (u : SchemesCurvesNs174 V)
    (h1 : SchemesCurvesNs138 α u s) (h2 : SchemesCurvesNs138 (α ≫ φ) u B) :
    SchemesCurvesNs138 φ s B := by
  have hbc : SchemesCurvesNs138 φ (B.schemeDef_66 φ) B := schemes_curves_prop_of_scheme_lem_712 B φ
  have h_step_hyp_15248 : SchemesCurvesNs138 α ((B.schemeDef_66 φ).schemeDef_66 α) (B.schemeDef_66 φ) :=
    schemes_curves_prop_of_scheme_lem_712 (B.schemeDef_66 φ) α
  have e : u.SchemesCurvesNs26 ((B.schemeDef_66 φ).schemeDef_66 α) := h2.convex_measure_mem_lem_14 (h_step_hyp_15248.comp hbc)
  exact hbc.schemes_curves_prop_of_scheme_lem_502 (SchemesCurvesNs138.core_arithmetic_prop_lem_28 h1 h_step_hyp_15248 e).symm

theorem schemes_curves_prop_of_scheme_lem_678 (R : SchemesCurvesNs402.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    IsSchemeExistsPred14 R := by
  intro hcover k hk core_arithmetic_exists_lem_758 Y p h_step_hyp_10490 h_step_hyp_10442 hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, h_step_hyp_37136, h_step_hyp_18566⟩ := SchemeStruct Y
  have : AlgebraicGeometry.IsAffine (schemeSchemeDef_48 Y U) := schemes_curves_prop_of_scheme_lem_262 Y U h_step_hyp_37136
  have : CompactSpace ↥(schemeSchemeDef_48 Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (schemeDef_148 Y U) :=
    surj_prop_of_scheme_lem_18 Y U h_step_hyp_18566
  obtain ⟨V, sV, r, h_step_hyp_28078, h_step_hyp_38510, h_step_hyp_35064, h_eq_hyp_5976, h_step_hyp_38038, h_step_hyp_48824, hrq⟩ :=
    scheme_exists_lem_16 Y p U h_step_hyp_37136 (schemeSchemeDef_48 Y U)
      (schemeDef_148 Y U ≫ p) (schemeDef_148 Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (schemeDef_148 Y U) (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_42 Y U (schemeSchemeDef_48 Y U) (schemeDef_148 Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (schemeDef_148 Y U) (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_664 Y U (schemeSchemeDef_48 Y U) (schemeDef_148 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (schemeDef_148 Y U) (schemeDef_148 Y U)) :=
    surj_prop_of_scheme_lem_10 Y U h_step_hyp_18566 (schemeSchemeDef_48 Y U)
      (schemeDef_148 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (schemeDef_148 Y U) (schemeDef_148 Y U)) :=
    surj_prop_of_scheme_lem_6 Y U (schemeSchemeDef_48 Y U)
      (schemeDef_148 Y U) V r
  have polynomial_rings_eq_lem_774 : (r ≫ pullback.fst (schemeDef_148 Y U) (schemeDef_148 Y U)) ≫
      (schemeDef_148 Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have norm_le_lem_540 : (r ≫ pullback.snd (schemeDef_148 Y U) (schemeDef_148 Y U)) ≫
      (schemeDef_148 Y U ≫ p) = sV := by
    have h := schemes_curves_eq_of_scheme_lem_230 Y U (schemeSchemeDef_48 Y U)
      (schemeDef_148 Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have core_arithmetic_eq_lem_1284 := hcover k (schemeSchemeDef_48 Y U) V (schemeDef_148 Y U ≫ p) sV
    (r ≫ pullback.fst (schemeDef_148 Y U) (schemeDef_148 Y U)) polynomial_rings_eq_lem_774
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have polynomial_rings_eq_lem_2624 := hcover k (schemeSchemeDef_48 Y U) V (schemeDef_148 Y U ≫ p) sV
    (r ≫ pullback.snd (schemeDef_148 Y U) (schemeDef_148 Y U)) norm_le_lem_540
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := val_lt_lem_66 (schemeDef_148 Y U) r
    (R k (schemeSchemeDef_48 Y U) (schemeDef_148 Y U ≫ p)) (R k V sV) core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
  refine ⟨B, hB.schemes_curves_ne_of_scheme_lem_6
    (fun i hi => hR k (schemeSchemeDef_48 Y U) (schemeDef_148 Y U ≫ p) i hi), ?_⟩
  intro W' q' h_step_hyp_48698 h_step_hyp_35966 h_step_hyp_2736 h_step_hyp_41334 φ h_step_hyp_59870 h_mem_hyp_576 h_step_hyp_62652
  have : AlgebraicGeometry.Surjective φ := ⟨h_step_hyp_62652⟩
  obtain ⟨V', h_step_hyp_36940, r', h_step_hyp_21732, h_step_hyp_2948, h_step_hyp_50140, h_step_hyp_58144, h_step_hyp_8002, h_step_hyp_35670, h_step_hyp_9770⟩ :=
    scheme_exists_lem_16 Y p U h_step_hyp_37136 W' q' φ h_mem_hyp_576
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_42 Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_664 Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (schemeDef_148 Y U)) :=
    surj_prop_of_scheme_lem_10 Y U h_step_hyp_18566 W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (schemeDef_148 Y U)) :=
    surj_prop_of_scheme_lem_6 Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (schemeDef_148 Y U)) ≫ q' = h_step_hyp_36940 := by
    rw [Category.assoc]
    exact h_step_hyp_9770
  have hβ : (r' ≫ pullback.snd φ (schemeDef_148 Y U)) ≫ (schemeDef_148 Y U ≫ p) = h_step_hyp_36940 := by
    have h := schemes_curves_eq_of_scheme_lem_230 Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, h_mem_hyp_576]
    exact h_step_hyp_9770
  have hu1 := hcover k W' V' q' h_step_hyp_36940 (r' ≫ pullback.fst φ (schemeDef_148 Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (schemeSchemeDef_48 Y U) V' (schemeDef_148 Y U ≫ p) h_step_hyp_36940
    (r' ≫ pullback.snd φ (schemeDef_148 Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have h_step_hyp_57902 : (r' ≫ pullback.fst φ (schemeDef_148 Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (schemeDef_148 Y U)) ≫ schemeDef_148 Y U := by
    simp only [Category.assoc]
    exact schemes_curves_eq_of_scheme_lem_230 Y U W' φ V' r'
  have hfin : SchemesCurvesNs138 ((r' ≫ pullback.fst φ (schemeDef_148 Y U)) ≫ φ)
      (R k V' h_step_hyp_36940) B := by
    rw [h_step_hyp_57902]
    exact hu2.comp hB
  exact schemes_curves_prop_of_surj_scheme_lem_4 φ (r' ≫ pullback.fst φ (schemeDef_148 Y U))
    (R k W' q') B (R k V' h_step_hyp_36940) hu1 hfin

end SchemesCurvesNs936

end
