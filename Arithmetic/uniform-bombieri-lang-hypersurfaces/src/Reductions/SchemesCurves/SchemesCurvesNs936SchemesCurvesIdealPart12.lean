import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

private theorem schemes_curves_prop_of_ideal_scheme_lem_192 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (h_exists_hyp_198 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ m * B = (d.idealAbsDef_8 A m i).comap (d.map i))
    (h_exists_hyp_102 : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map i) (d.center i) ^ (m - l) * B =
        (d.idealAbsDef_8 K (m - l) i).comap (d.map i)) :
    d.idealAbsDef_8 K (m - l) t ^ m ≤ d.idealAbsDef_8 A m t ^ (m - l) := by
  revert ht h_exists_hyp_198 h_exists_hyp_102
  induction t with
  | zero =>
      intro _ _ _
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130,
        ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht h_exists_hyp_198 h_exists_hyp_102
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 (d.map n) (d.center n)) :=
        schemes_curves_prop_of_ideal_scheme_lem_522 (d.prop_fld_1030 n hn)
      exact schemes_curves_prop_of_ideal_scheme_lem_34 d K A m l n h_step_hyp_53988
        (h_exists_hyp_102 n (Nat.lt_succ_self n)) (h_exists_hyp_198 n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => h_exists_hyp_198 i (Nat.lt_succ_of_lt hi))
          (fun i hi => h_exists_hyp_102 i (Nat.lt_succ_of_lt hi)))

theorem ideal_prop_of_supp_lem {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : SchemesCurvesNs430 X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : SchemesCurvesBaseNs2 (d.proj t ≫ p) (d.center t) E)
    (h_step_hyp_30152 : ↑(d.center t).support ⊆ IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map t) (d.center t) ^ n * B = (d.idealAbsDef_8 A n t).comap (d.map t) := by
  have hle : d.idealAbsDef_8 A n t ≤ d.center t ^ n :=
    schemes_curves_le_of_ideal_supp_lem_8 (d.proj t ≫ p) (d.center t) (d.idealAbsDef_8 A n t) E hE n h_step_hyp_30152
  obtain ⟨B, hB, -⟩ :=
    ideal_eq_lem_192 (d.map t) (d.center t) (d.idealAbsDef_8 A n t) n
      (d.prop_fld_1030 t ht) hle
  exact ⟨B, hB⟩

end SchemesCurvesNs430

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_lem_98
    (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (h_step_hyp_48842 : SchemesCurvesNs350 T.base T.schemesCurvesDef_52 I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (h_exists_hyp_198 : ∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i))
    (h_exists_hyp_92 : ∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (idealDef_296 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)) :
    idealDef_296 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (idealDef_220 hres hno T j hj I₀ E₀ s hpr).length := by
    rw [schemes_curves_eq_of_ideal_lem_212 hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact SchemesCurvesNs430.schemes_curves_prop_of_ideal_scheme_lem_192 (idealDef_220 hres hno T j hj I₀ E₀ s hpr)
    (idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀) I₀ T.mult l
    (SchemesCurvesNs350.artin_galois_le_of_nat_deg_lem T.base T.schemesCurvesDef_52 h_step_hyp_48842 hl) t ht' h_exists_hyp_198 h_exists_hyp_92

end SchemesCurvesNs70

end SchemesCurvesNs936

end
