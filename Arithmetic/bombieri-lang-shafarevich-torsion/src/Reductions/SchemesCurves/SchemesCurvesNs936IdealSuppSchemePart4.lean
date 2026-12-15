import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

def IsIdealSuppSchemeEqPred : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), SchemesCurvesNs742 π Z →
      ∀ x' : ↥X', x' ∉ (idealIdealSchemeDef_24 π Z).support →
        ∀ A : T.scheme.IdealSheafData, idealIdealDef_62 (A.comap π) x' = idealIdealDef_62 A (π x')

theorem schemes_curves_prop_lem_592 (h : SchemesCurvesNs584.{u}) :
    IsIdealSuppSchemeEqPred.{u} :=
  h.prop_fld_1662

theorem schemes_curves_subset_of_ideal_supp_lem (h_eq_hyp_9550 : IsIdealSuppSchemeEqPred.{u})
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : SchemesCurvesNs742 π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (IsConvexMeasureExistsPred82 : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 J μ)
    (J' : X'.IdealSheafData)
    (hJ' : idealIdealSchemeDef_24 π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    IsIdealAbsIdealIffPred2 J' c ⊆ ⇑π ⁻¹' IsIdealAbsIdealIffPred2 J c := by
  intro x' hx'
  rw [Set.mem_preimage, schemes_curves_iff_of_ideal_lem_38]
  by_cases hE : x' ∈ (idealIdealSchemeDef_24 π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_404 π Z]
      exact hE
    have h_mem_hyp_2958 : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] using hmem
    have h2 : (μ : ℕ∞) ≤ idealIdealDef_62 J (π x') := (schemes_curves_iff_of_ideal_lem_38 J μ (π x')).1 (IsConvexMeasureExistsPred82 h_mem_hyp_2958)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : idealIdealDef_62 (J.comap π) x' = idealIdealDef_62 J (π x') := h_eq_hyp_9550 T hT X' π Z hπ x' hE J
    have h2 := schemes_curves_le_of_ideal_lem_152 (idealIdealSchemeDef_24 π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ idealIdealDef_62 J' x' := (schemes_curves_iff_of_ideal_lem_38 J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem schemes_curves_eq_of_scheme_lem_818 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.IsAbsEqPred4 i)) : s.ideal_prime_eq_zero_lem h x = x :=
  congrFun (congrArg (fun f : s.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i => (f : ↥(s.IsAbsEqPred4 i) → ↥(s.IsAbsEqPred4 i)))
    (s.schemes_curves_eq_lem_2952 h)) x

private theorem schemes_curves_eq_of_scheme_lem_400 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.IsAbsEqPred4 l)) :
    s.ideal_prime_eq_zero_lem hij (s.ideal_prime_eq_zero_lem hjl x) = s.ideal_prime_eq_zero_lem (hij.trans hjl) x := by
  have h := s.schemes_curves_eq_lem_2442 hij hjl
  calc s.ideal_prime_eq_zero_lem hij (s.ideal_prime_eq_zero_lem hjl x) = (s.ideal_prime_eq_zero_lem hjl ≫ s.ideal_prime_eq_zero_lem hij) x := rfl
    _ = s.ideal_prime_eq_zero_lem (hij.trans hjl) x := by rw [h]

namespace SchemesCurvesNs590

theorem schemes_curves_subset_lem_24 (h_eq_hyp_9550 : IsIdealSuppSchemeEqPred.{u})
    (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56)
    (zmodDef_48 : ∀ i ≤ s.toSchemesCurvesNs174.length, (T.artinGaloisDef_40 s i).CoreArithmeticModelNs)
    (i : ℕ) (hi : i < s.toSchemesCurvesNs174.length) (c : ℕ) (hc : c ≤ T.mult) :
    IsIdealAbsIdealIffPred2 (s.ideal (i + 1)) c ⊆
      ⇑(s.toSchemesCurvesNs174.schemesCurvesDef_78 i) ⁻¹' IsIdealAbsIdealIffPred2 (s.ideal i) c := by
  have h_eq_hyp_7176 := zmodDef_48 i (le_of_lt hi)
  exact schemes_curves_subset_of_ideal_supp_lem h_eq_hyp_9550 (T.artinGaloisDef_40 s i) h_eq_hyp_7176
    (s.toSchemesCurvesNs174.center i) (s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)) (s.toSchemesCurvesNs174.schemesCurvesDef_78 i)
    (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 i hi) (s.ideal i) T.mult (s.prop_fld_1038 i hi)
    (s.ideal (i + 1)) (s.prop_fld_1732 i hi) c hc

theorem schemes_curves_subset_lem_16 (h_eq_hyp_9550 : IsIdealSuppSchemeEqPred.{u})
    (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56)
    (zmodDef_48 : ∀ i ≤ s.toSchemesCurvesNs174.length, (T.artinGaloisDef_40 s i).CoreArithmeticModelNs)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toSchemesCurvesNs174.length) :
    IsIdealAbsIdealIffPred2 (s.ideal j) c ⊆ ⇑(s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem hij) ⁻¹' IsIdealAbsIdealIffPred2 (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, schemes_curves_eq_of_scheme_lem_818]
      exact hx
  | succ j hij ih =>
      intro hj1
      have h_lt_hyp_788 : j < s.toSchemesCurvesNs174.length := Nat.lt_of_succ_le hj1
      have core_arithmetic_exists_lem_630 := schemes_curves_subset_lem_24 h_eq_hyp_9550 T s zmodDef_48 j h_lt_hyp_788 c hc
      have h_eq_hyp_6674 := ih (le_of_lt h_lt_hyp_788)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toSchemesCurvesNs174.schemesCurvesDef_78 j x ∈ IsIdealAbsIdealIffPred2 (s.ideal j) c := core_arithmetic_exists_lem_630 hx
      have h2 : s.toSchemesCurvesNs174.ideal_prime_eq_zero_lem hij (s.toSchemesCurvesNs174.schemesCurvesDef_78 j x) ∈
          IsIdealAbsIdealIffPred2 (s.ideal i) c := h_eq_hyp_6674 h1
      rw [s.toSchemesCurvesNs174.schemes_curves_eq_lem_2434 j, schemes_curves_eq_of_scheme_lem_400] at h2
      exact h2

end SchemesCurvesNs590

end SchemesCurvesNs936
