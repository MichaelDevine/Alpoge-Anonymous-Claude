import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart62
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_iff_lem_94 (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem schemes_curves_iff_of_ideal_scheme_lem_26 {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    idealIdealDef_62 I x ≤ (m : ℕ∞) ↔ x ∉ IsIdealAbsIdealIffPred2 I (m + 1) := by
  rw [schemes_curves_iff_of_ideal_lem_38]
  exact schemes_curves_iff_lem_94 (idealIdealDef_62 I x) m

theorem supp_iff_of_ideal_scheme_lem_2 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (idealAbsDef_28 k p m I).support ↔ idealIdealDef_62 I x ≤ (m : ℕ∞) := by
  have h0 := supp_eq_of_ideal_scheme_lem_4 k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (idealAbsDef_28 k p m I).support ↔ x ∈ IsIdealAbsIdealIffPred2 I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [schemes_curves_iff_of_ideal_scheme_lem_26, hiff]

theorem schemes_curves_iff_of_ideal_scheme_lem_34 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    IsIdealPrimeAbsExistsPred4 (idealAbsDef_28 k p m I) x = ⊤ ↔ idealIdealDef_62 I x ≤ (m : ℕ∞) := by
  rw [← supp_iff_of_ideal_scheme_lem_2 k p I m x,
    supp_iff_of_ideal_lem_14]
  simp

theorem schemes_curves_le_of_ideal_scheme_lem_192 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : idealIdealDef_62 I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    idealIdealDef_62 (idealIdealDef_22 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (π ≫ p) := schemes_curves_prop_lem_546 IsConvexMeasureExistsPred82 hπ
  have h1 : IsIdealPrimeAbsExistsPred4 (idealAbsDef_28 k p m I) (π.base x₁) = ⊤ :=
    (schemes_curves_iff_of_ideal_scheme_lem_34 k p I m (π.base x₁)).2 hz
  have h2 : (idealAbsDef_28 k p m I).comap π ≤
      idealIdealSchemeDef_24 π Z ^ (m - m) *
        idealAbsDef_28 k (π ≫ p) m (idealIdealDef_22 π Z I m hπ hI) :=
    schemes_curves_prop_of_ideal_scheme_lem_556 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : IsIdealPrimeAbsExistsPred4 ((idealAbsDef_28 k p m I).comap π) x₁ = ⊤ := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_734, h1, Ideal.map_top]
  have h4 := schemes_curves_le_of_ideal_lem_36 h2 x₁
  rw [h3, top_le_iff] at h4
  exact (schemes_curves_iff_of_ideal_scheme_lem_34 k (π ≫ p)
    (idealIdealDef_22 π Z I m hπ hI) m x₁).1 h4

theorem schemes_curves_le_of_ideal_scheme_lem_62 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : idealIdealDef_62 I (π.base x₁) ≤ (m : ℕ∞)) :
    idealIdealDef_62 (idealIdealDef_22 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  schemes_curves_le_of_ideal_scheme_lem_192 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem schemes_curves_le_of_ideal_scheme_lem_136 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    idealIdealDef_62 (idealIdealDef_22 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  schemes_curves_le_of_ideal_scheme_lem_192 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI z
    ((schemes_curves_iff_of_ideal_scheme_lem_26 I m z).2 hz) x₁ hx₁

theorem schemes_curves_le_of_ideal_scheme_lem_42 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, idealIdealDef_62 I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    idealIdealDef_62 (idealIdealDef_22 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  schemes_curves_le_of_ideal_scheme_lem_192 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem schemes_curves_le_of_ideal_scheme_lem_80 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, idealIdealDef_62 I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    idealIdealDef_62 (idealIdealDef_22 π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  schemes_curves_le_of_ideal_scheme_lem_192 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem schemes_curves_subset_of_ideal_scheme_lem_2 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    IsIdealAbsIdealIffPred2 (idealIdealDef_22 π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' IsIdealAbsIdealIffPred2 I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, schemes_curves_iff_of_ideal_lem_38] at hz
  have h := schemes_curves_le_of_ideal_scheme_lem_136 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [schemes_curves_iff_of_ideal_lem_38] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem schemes_curves_eq_of_ideal_scheme_lem_264 (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) (hπ : SchemesCurvesNs742 π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : IsIdealAbsIdealIffPred2 I (m + 1) = (∅ : Set X)) :
    IsIdealAbsIdealIffPred2 (idealIdealDef_22 π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := schemes_curves_subset_of_ideal_scheme_lem_2 k p π Z E IsConvexMeasureExistsPred82 hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end SchemesCurvesNs936
