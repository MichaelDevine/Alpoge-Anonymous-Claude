import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Card62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme82
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_332 {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_eq_lem_612 (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (cardDef_62 m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => cardDef_80 m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [schemes_curves_iff_of_card_lem_2] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (schemes_curves_prop_of_card_lem_2 m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ h_zmod_eq_hyp_14
    exact (cardDef_80 m ({a} : Finset (Fin m))).injective h_zmod_eq_hyp_14
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := card_eq_lem_482 m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, schemes_curves_mem_of_card_lem m S a hb2 ht, ht⟩

namespace SchemesCurvesNs552

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem schemes_curves_eq_lem_3162 (C : SchemesCurvesNs552 p τ I c) :
    C.val_fld_2428.idealDef_22.comap C.val_fld_2428.idealDef_22.subschemeι = ⊥ :=
  schemes_curves_eq_of_ideal_scheme_lem_332 C.val_fld_2428.idealDef_22

theorem scheme_eq_of_closed_lem_16 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.closedDef =
      (Scheme.Hom.ker C.schemesCurvesDef_66).comap C.val_fld_2428.idealDef_22.subschemeι := by
  have h := Scheme.Hom.ker_comp C.closedDef C.val_fld_2428.idealDef_22.subschemeι
  rw [C.schemes_curves_eq_of_closed_lem_2] at h
  rw [h, schemes_curves_eq_of_ideal_closed_lem_22]

theorem schemes_curves_prop_of_closed_lem_8 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsSchemePropPred12 (C.val_fld_2428.idealDef_22.subschemeι ≫ C.proj ≫ p) C.closedDef
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_exists_lem_184 C.val_fld_2428 (C.schemesCurvesDef_66.base x)
  have h_mem_hyp_3358 : C.schemesCurvesDef_66.base x ∈ C.val_fld_2428.schemesCurvesDef_558 i := by
    rw [← hy]
    exact Set.mem_range_self y
  have h_step_hyp_62638 : C.val_fld_2428.schemeDef_122.base (C.schemesCurvesDef_66.base x) ∈ C.val_fld_2428.val_fld_1310 i := by
    rw [← hy]
    exact SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_mem_lem_316 C.val_fld_2428 i y
  have h1 : τ.base (C.schemesCurvesDef_682.base x)
      = C.val_fld_2428.schemeDef_122.base (C.schemesCurvesDef_66.base x) := by
    have h0 : C.schemesCurvesDef_682 ≫ τ = C.schemesCurvesDef_66 ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.schemeDef_62 ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, h_norm_le_hyp_172⟩ | ⟨n, ch, S, j, hcard, h_mem_hyp_3684, det_exists_lem_30, hloc⟩
  · exfalso
    refine h_norm_le_hyp_172 (C.schemesCurvesDef_682.base x) ?_
    rw [h1]
    exact h_step_hyp_62638
  · have h_step_hyp_37136 : IsAffineOpen (C.val_fld_2428.schemesCurvesDef_558 i) :=
      SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_prop_lem_284 C.val_fld_2428 i (C.prop_fld_2292 i)
    have h_scheme_hyp_52 : Scheme.Hom.ker C.schemesCurvesDef_66
        = (Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122 := C.scheme_eq_of_closed_lem_24
    have hH : idealSchemeIdealDef_4 C.val_fld_2428.idealDef_22 (C.val_fld_2428.schemesCurvesDef_558 i) =
        (C.val_fld_2428.schemesCurvesDef_274 i ch).mvpolyPolyIdealDef_54 {j} := by
      rw [SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2212 C.val_fld_2428 i,
        SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_3846 C.val_fld_2428 i ch {j}, hloc]
    have h2 := SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_of_ideal_lem_86
      C.val_fld_2428 i (Scheme.Hom.ker τ)
    have h3 := SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_3846 C.val_fld_2428 i ch S
    have IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 (Scheme.Hom.ker C.schemesCurvesDef_66) (C.val_fld_2428.schemesCurvesDef_558 i) =
        (C.val_fld_2428.schemesCurvesDef_274 i ch).mvpolyPolyIdealDef_54 S := by
      rw [h_scheme_hyp_52, h3]
      exact h2.trans (by rw [det_exists_lem_30])
    have hb : C.val_fld_2428.idealDef_22.subschemeι.base (C.closedDef.base x)
        = C.schemesCurvesDef_66.base x := by
      have h4 := congrArg (fun f : C.schemeDef_62 ⟶ C.val_fld_2428.matrix_linear_eq_lem_60 => f.base x)
        C.schemes_curves_eq_of_closed_lem_2
      simpa using h4
    refine ⟨C.val_fld_2428.idealDef_22.subschemeι ⁻¹ᵁ C.val_fld_2428.schemesCurvesDef_558 i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.val_fld_2428.schemesCurvesDef_274 i ch).cardIdealDef h_step_hyp_37136 C.val_fld_2428.idealDef_22 {j} hH,
      cardDef_62 n S j, ?_, ?_⟩
    · show C.val_fld_2428.idealDef_22.subschemeι.base (C.closedDef.base x) ∈
        C.val_fld_2428.schemesCurvesDef_558 i
      rw [hb]
      exact h_mem_hyp_3358
    · rw [card_eq_lem_612 n S j h_mem_hyp_3684, hcard]
    · rw [C.scheme_eq_of_closed_lem_16]
      exact schemes_curves_eq_of_ideal_lem_326 (C.val_fld_2428.schemesCurvesDef_274 i ch)
        h_step_hyp_37136 (Scheme.Hom.ker C.schemesCurvesDef_66) C.val_fld_2428.idealDef_22 S j IsConvexMeasureExistsPred82 hH

theorem schemes_curves_prop_of_closed_lem_6 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.closedDef := by
  have h_scheme_hyp_52 : Scheme.Hom.ker C.schemesCurvesDef_66
      = (Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122 := C.scheme_eq_of_closed_lem_24
  have h_eq_hyp_322 : Scheme.Hom.ker C.schemesCurvesDef_66 = C.val_fld_2428.idealDef_22 := by
    rw [h_scheme_hyp_52]
    refine SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_of_ideal_lem_260 C.val_fld_2428 (fun i => ?_)
    have e1 : C.val_fld_2428.idealDef_22.comap (C.val_fld_2428.schemeDef_110 i)
        = C.val_fld_2428.polyIdealDef i :=
      SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2000 C.val_fld_2428 i
    have e2 : ((Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122).comap
          (C.val_fld_2428.schemeDef_110 i)
        = idealSchemeIdealDef_4 (Scheme.Hom.ker τ) (C.val_fld_2428.val_fld_1310 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2356 C.val_fld_2428 i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, h_norm_le_hyp_172⟩ | ⟨n, ch, S, j, hcard, h_mem_hyp_3684, det_exists_lem_30, hloc⟩
    · rw [hloc]
      exact schemes_curves_eq_of_closed_scheme_lem_6 τ (C.val_fld_2428.val_fld_1310 i) h_norm_le_hyp_172
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at h_mem_hyp_3684
        rw [h_mem_hyp_3684]
      rw [det_exists_lem_30, hloc, hS]
  have h_ne_hyp_294 : Scheme.Hom.ker C.closedDef = ⊥ := by
    rw [C.scheme_eq_of_closed_lem_16, h_eq_hyp_322, C.schemes_curves_eq_lem_3162]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h_ne_hyp_294

end SchemesCurvesNs552

end SchemesCurvesNs936

end
