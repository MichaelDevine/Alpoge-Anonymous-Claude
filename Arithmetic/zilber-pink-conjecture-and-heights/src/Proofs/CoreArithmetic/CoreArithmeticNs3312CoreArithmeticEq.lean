import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem core_arithmetic_eq_lem_4058 {G : ℕ} (v : complexAnalyticDef_90 G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem matrix_eq_lem_2478 {G : ℕ} {τ : ArtinGaloisNs1088 G} (h : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, mvpolyPolySuppDef_10]
  · simp only [sym, of_apply, dif_neg e, mvpolyPolySuppDef_10, h.apply]
theorem core_arithmetic_eq_lem_766 {G : ℕ} (v : complexAnalyticDef_90 G) : mvpolyPolySuppDef_10 (sym v) = v := funext fun p => by simp only [mvpolyPolySuppDef_10, sym, of_apply, dif_pos p.2]
theorem core_arithmetic_le_lem_4088 {G : ℕ} (v z : complexAnalyticDef_90 G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
