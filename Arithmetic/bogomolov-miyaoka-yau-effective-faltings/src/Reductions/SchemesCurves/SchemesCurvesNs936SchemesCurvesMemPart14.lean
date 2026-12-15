import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936AbsLe2268
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs164

theorem schemes_curves_mem_of_ideal_scheme_lem_56 {X Y : Scheme.{u}} {ι : Type v} (f : X ⟶ Y)
    (I : ι → Y.IdealSheafData) (S : Finset ι) :
    (⨆ j ∈ S, I j).comap f = ⨆ j ∈ S, (I j).comap f := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

theorem schemes_curves_mem_of_ideal_scheme_lem {X : Scheme.{u}} {ι : Type v} (U : X.Opens)
    (I : ι → X.IdealSheafData) (S : Finset ι) :
    idealSchemeIdealDef_4 (⨆ j ∈ S, I j) U = ⨆ j ∈ S, idealSchemeIdealDef_4 (I j) U :=
  schemes_curves_mem_of_ideal_scheme_lem_56 U.ι I S

private theorem ideal_scheme_eq_lem_34 {X : Scheme.{u}} [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop, Ideal.map_sup]

theorem schemes_curves_eq_lem_3430 (k : Type u) [Field k] (m : ℕ) (j : Fin m)
    (S : Finset (Fin m)) :
    idealDef_246 k m (insert j S) =
      idealDef_246 k m {j} ⊔ idealDef_246 k m S := by
  classical
  rw [ideal_scheme_eq_lem_48, ideal_scheme_eq_lem_48, ideal_scheme_eq_lem_48,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.coe_singleton,
    Set.image_singleton, ideal_scheme_eq_lem_34]

theorem schemes_curves_mem_lem_282 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    idealDef_246 k m S = ⨆ j ∈ S, idealDef_246 k m {j} := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [schemes_curves_eq_lem_3544]
  · intro a s _ ih
    rw [schemes_curves_eq_lem_3430, ih, Finset.iSup_insert]

theorem schemes_curves_mem_of_scheme_lem_8 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) (c : SchemesCurvesNs632 p U m)
    (S : Finset (Fin m)) :
    c.mvpolyPolyIdealDef_54 S = ⨆ j ∈ S, c.mvpolyPolyIdealDef_54 {j} := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, schemes_curves_mem_lem_282, schemes_curves_mem_of_ideal_scheme_lem_56]
  exact iSup_congr fun j => iSup_congr fun _ => (c.schemes_curves_eq_of_scheme_lem_210 {j}).symm

theorem supp_mem_lem_74 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → idealIdealDef_62 D x = 1 := by
  intro T hT D hD x hx
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  obtain ⟨_, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).1 hT.val_fld_1686
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).convex_measure_exists_lem_112
  obtain ⟨i, hi, h_le_hyp_12454⟩ := List.mem_iff_getElem.1 hD
  cases hai : a i with
  | none =>
      refine absurd hx (supp_prop_of_ideal_scheme_lem_2 D U ?_ x hxU)
      rw [← h_le_hyp_12454]
      exact hnone i hi hai
  | some t =>
      obtain ⟨V, m', hxV, hVU', hV, -⟩ := schemes_curves_exists_of_scheme_lem_24 T.schemesCurvesDef_52 x U hxU
      have h_step_hyp_40914 : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {t} := by
        rw [← h_le_hyp_12454]
        exact hsome i hi t hai
      have h_step_hyp_9514 : idealSchemeIdealDef_4 D V = (c.core_arithmetic_prop_of_inj_lem hVU').mvpolyPolyIdealDef_54 {t} :=
        schemes_curves_eq_of_ideal_lem_314 hVU' c D {t} h_step_hyp_40914
      exact schemes_curves_eq_of_ideal_supp_lem_24 T.schemesCurvesDef_52 hV
        (c.core_arithmetic_prop_of_inj_lem hVU') t D h_step_hyp_9514 x hxV hx

theorem schemes_curves_prop_lem_1528 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52) := by
  classical
  intro T hT J
  refine schemes_curves_prop_of_ideal_supp_lem_90 (p := T.schemesCurvesDef_52) (idealIdealDef_14 T.boundary J) ?_
  intro x hx
  obtain ⟨_, hpos⟩ := (schemes_curves_prop_of_ideal_scheme_lem_582 T.schemesCurvesDef_52 T.boundary).1 hT.val_fld_1686
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := (hpos x).convex_measure_exists_lem_112
  have hle : ∀ j ∈ J, T.boundary.get j ≤ idealIdealDef_14 T.boundary J := by
    intro j hj
    rw [schemes_curves_mem_of_ideal_lem_32]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => T.boundary.get j) j hj
  have hxj : ∀ j ∈ J, x ∈ (T.boundary.get j).support := by
    intro j hj
    rw [supp_iff_of_ideal_lem_14]
    intro hcon
    have h2 := schemes_curves_le_of_ideal_lem_36 (hle j hj) x
    rw [hcon] at h2
    exact (supp_iff_of_ideal_lem_14 _ _).1 hx (top_le_iff.1 h2)
  have h_exists_hyp_36 : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    cases haj : a (j : ℕ) with
    | none =>
        refine absurd (hxj j hj)
          (supp_prop_of_ideal_scheme_lem_2 _ U ?_ x hxU)
        rw [List.get_eq_getElem]
        exact hnone (j : ℕ) j.isLt haj
    | some t => exact ⟨t, rfl⟩
  refine ⟨U, hxU, m, c, J.biUnion (fun j => (a (j : ℕ)).toFinset), ?_⟩
  have h1 : idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) U
      = ⨆ j ∈ J, idealSchemeIdealDef_4 (T.boundary.get j) U := by
    rw [schemes_curves_mem_of_ideal_lem_32]
    exact schemes_curves_mem_of_ideal_scheme_lem U (fun j => T.boundary.get j) J
  have h2 : c.mvpolyPolyIdealDef_54 (J.biUnion (fun j => (a (j : ℕ)).toFinset))
      = ⨆ t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset), c.mvpolyPolyIdealDef_54 {t} :=
    schemes_curves_mem_of_scheme_lem_8 T.schemesCurvesDef_52 U m c _
  rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨t, ht⟩ := h_exists_hyp_36 j hj
    have hres : idealSchemeIdealDef_4 (T.boundary.get j) U = c.mvpolyPolyIdealDef_54 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    have htS : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset) :=
      Finset.mem_biUnion.2 ⟨j, hj, by simp [ht]⟩
    rw [hres]
    exact le_iSup₂
      (f := fun t (_ : t ∈ J.biUnion (fun j => (a (j : ℕ)).toFinset)) =>
        c.mvpolyPolyIdealDef_54 ({t} : Finset (Fin m))) t htS
  · refine iSup_le fun t => iSup_le fun htS => ?_
    obtain ⟨j, hj, matrix_linear_eq_lem_4026⟩ := Finset.mem_biUnion.1 htS
    have ht : a (j : ℕ) = some t := Option.mem_def.1 (Option.mem_toFinset.1 matrix_linear_eq_lem_4026)
    have hres : idealSchemeIdealDef_4 (T.boundary.get j) U = c.mvpolyPolyIdealDef_54 {t} := by
      rw [List.get_eq_getElem]
      exact hsome (j : ℕ) j.isLt t ht
    rw [← hres]
    exact le_iSup₂ (f := fun j (_ : j ∈ J) => idealSchemeIdealDef_4 (T.boundary.get j) U) j hj

end SchemesCurvesNs164

end SchemesCurvesNs936

end
