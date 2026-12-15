import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem schemes_curves_eq_zero_lem_112
    (h : SchemesCurvesNs350 k p I m) (x : X) :
    idealIdealDef_62 I x = 0 ∨ (m : ℕ∞) ≤ idealIdealDef_62 I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : idealIdealDef_62 I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : idealAbsDef_28 k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    SchemesCurvesNs350.artin_galois_le_of_nat_deg_lem k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have h_step_hyp_30152 : idealIdealDef_62 I x ≤ idealIdealDef_62 (idealAbsDef_28 k p (m - 1) I ^ m) x :=
    schemes_curves_le_of_ideal_lem_88 hle x
  rw [schemes_curves_eq_of_ideal_scheme_lem_968 k p (idealAbsDef_28 k p (m - 1) I) m x] at h_step_hyp_30152
  have coeff_ne_zero_of_val_lem : idealIdealDef_62 (idealAbsDef_28 k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h_step_hyp_30152
    exact h0 (le_antisymm h_step_hyp_30152 (by exact zero_le))
  have hmem : x ∈ (idealAbsDef_28 k p (m - 1) I).support := by
    by_contra hc
    exact coeff_ne_zero_of_val_lem ((supp_iff_of_ideal_lem_4 _ x).mpr hc)
  have heq := supp_eq_of_ideal_scheme_lem_4 k p I hm1
  have hx : x ∈ IsIdealAbsIdealIffPred2 I m := by
    rw [← heq]
    exact hmem
  exact (schemes_curves_iff_of_ideal_lem_38 I m x).mp hx

theorem schemes_curves_eq_lem_2588
    (h : SchemesCurvesNs350 k p I m) (hm : 1 ≤ m) :
    IsIdealAbsIdealIffPred2 I m = IsIdealAbsIdealIffPred2 I 1 := by
  apply Set.Subset.antisymm
  · exact schemes_curves_subset_of_ideal_lem I hm
  · intro x hx
    rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
    rcases schemes_curves_eq_zero_lem_112 k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem supp_eq_lem_30
    (h : SchemesCurvesNs350 k p I m) (hm : 1 ≤ m) :
    IsIdealAbsIdealIffPred2 I m = (I.support : Set X) := by
  ext x
  rw [schemes_curves_iff_of_ideal_lem_38]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 I x := le_trans (by exact_mod_cast hm) hx
    exact (supp_iff_of_ideal_lem_12 I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have coeff_ne_zero_of_val_lem : idealIdealDef_62 I x ≠ 0 := fun h0 =>
      (supp_iff_of_ideal_lem_4 I x).mp h0 hx'
    rcases schemes_curves_eq_zero_lem_112 k p I m h x with h0 | h0
    · exact absurd h0 coeff_ne_zero_of_val_lem
    · exact h0

theorem schemes_curves_le_of_supp_lem
    (h : SchemesCurvesNs350 k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ idealIdealDef_62 I x := by
  rcases schemes_curves_eq_zero_lem_112 k p I m h x with h0 | h0
  · exact absurd ((supp_iff_of_ideal_lem_4 I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem schemes_curves_mem_of_supp_lem_2
    (h : SchemesCurvesNs350 k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ IsIdealAbsIdealIffPred2 I m :=
  (schemes_curves_iff_of_ideal_lem_38 I m x).mpr (schemes_curves_le_of_supp_lem k p I m h hx)

theorem supp_subset_lem_74
    (h : SchemesCurvesNs350 k p I m) :
    (I.support : Set X) ⊆ IsIdealAbsIdealIffPred2 I m :=
  fun _ hx => schemes_curves_mem_of_supp_lem_2 k p I m h hx

end SchemesCurvesNs936
