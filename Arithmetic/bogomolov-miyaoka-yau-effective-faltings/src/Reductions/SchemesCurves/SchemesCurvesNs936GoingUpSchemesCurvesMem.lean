import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart67
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemesCurvesNs936

section GoingUp

variable (k : Type u) [Field k] [CharZero k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    [AlgebraicGeometry.Smooth (ι ≫ p)]

theorem schemes_curves_mem_of_ideal_lem_72
    (m : ℕ) (hm : 1 ≤ m) (A : X.IdealSheafData) (K : ℕ → X.IdealSheafData)
    (hdom : idealAbsDef_28 k p (m - 1) A
      ≤ ⨆ l ≤ m - 1, idealAbsDef_16 k p ι.ker (m - 1 - l) (K l))
    (h_step_hyp_48842 : ∀ l < m, K l ^ m ≤ A ^ (m - l))
    (y : S) (hy : y ∈ IsIdealAbsIdealIffPred2 (A.comap ι) m) :
    ι.base y ∈ IsIdealAbsIdealIffPred2 A m := by
  have hsupp : ι.base y ∈
      (⨆ l ≤ m - 1, idealAbsDef_16 k p ι.ker (m - 1 - l) (K l)).support := by
    refine supp_le_of_ideal_lem (m - 1)
      (fun l => idealAbsDef_16 k p ι.ker (m - 1 - l) (K l)) (ι.base y) ?_
    intro l hl
    have hlm : l < m := by omega
    have hml : 1 ≤ m - l := by omega
    apply (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30).mp
    refine Scheme.IdealSheafData.support_antitone
      (schemes_curves_le_of_ideal_closed_lem_6 k p ι (K l) (m - 1 - l)) ?_
    have deriv_coeff_nat_deg_le_lem_6 : ((K l).comap ι) ^ m ≤ (A.comap ι) ^ (m - l) := by
      have h1 : (K l ^ m).comap ι ≤ (A ^ (m - l)).comap ι :=
        Scheme.IdealSheafData.comap_mono ι (h_step_hyp_48842 l hlm)
      rwa [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36] at h1
    have hy2 : y ∈ IsIdealAbsIdealIffPred2 ((K l).comap ι) (m - l) :=
      schemes_curves_subset_of_ideal_scheme_lem_8 k (ι ≫ p) ((K l).comap ι) (A.comap ι) l m hlm deriv_coeff_nat_deg_le_lem_6 hy
    have core_arithmetic_exists_lem_630 := supp_eq_of_ideal_scheme_lem_4 k (ι ≫ p) ((K l).comap ι) hml
    rw [← core_arithmetic_exists_lem_630] at hy2
    have matrix_linear_eq_lem_5150 : m - 1 - l = m - l - 1 := by omega
    rw [matrix_linear_eq_lem_5150]
    exact hy2
  rw [← supp_eq_of_ideal_scheme_lem_4 k p A hm]
  exact Scheme.IdealSheafData.support_antitone hdom hsupp

end GoingUp

end SchemesCurvesNs936
