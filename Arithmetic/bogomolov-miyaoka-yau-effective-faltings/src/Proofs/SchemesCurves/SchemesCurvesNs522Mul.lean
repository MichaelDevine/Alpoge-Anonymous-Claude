import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs772
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : Value2 q f a) (h' : Value2 q g b) : Value2 q (f * g) (a * b) := schemes_curves_prop_lem_212 q h h'

theorem pow (h : Value2 q f a) (m : ℕ) : Value2 q (f ^ m) (a ^ m) := schemes_curves_prop_lem_982 q h m

theorem core_arithmetic_eq_lem_90 (h : Value2 q f a) (h' : a ≠ 0) : Value2 q f⁻¹ a⁻¹ := schemes_curves_prop_lem_1102 q core_arithmetic_eq_lem_13762.val_fld_1774 h h'

theorem convex_measure_mem_lem_14 (h : Value2 q f a) (h' : Value2 q g b) (e : f = g) : a = b :=
  schemes_curves_eq_lem_992 q core_arithmetic_eq_lem_13762.val_fld_1774 h (e ▸ h')

theorem convex_measure_mem_lem_12 (h : Value2 q f a) : f ∈ localRing (sum_eq_lem_44 q) := schemes_curves_mem_lem_118 q h

theorem ex (h : f ∈ localRing (sum_eq_lem_44 q)) : ∃ a, Value2 q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem mvpoly_poly_iff_lem (h : Value2 q f a) : a ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 q) f := by
  obtain ⟨φ, hφ, h_ne_zero_hyp_34⟩ := (core_arithmetic_eq_lem_13762.val_fld_1774 X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact h_ne_zero_hyp_34 _

theorem matrixDef_10 {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : IsFrame (sum_eq_lem_44 q) s u) :
    ∃ a : Fin n → L, (∀ i, Value2 q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (mvpoly_poly_iff_lem (ha i)).2 hi⟩

end SchemesCurvesNs772
end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
