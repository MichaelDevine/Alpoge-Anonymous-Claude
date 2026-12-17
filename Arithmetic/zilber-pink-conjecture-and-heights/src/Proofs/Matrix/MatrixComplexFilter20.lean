import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix7
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_8961
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_5282 {G : ℕ} (v : complexDef_360 G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem aux_eq_lem_13595 {G : ℕ} {τ : aux_sym_3628 G} (h : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, aux_sym_1184]
  · simp only [sym, of_apply, dif_neg e, aux_sym_1184, h.apply]
theorem aux_eq_lem_569 {G : ℕ} (v : complexDef_360 G) : aux_sym_1184 (sym v) = v := funext fun p => by simp only [aux_sym_1184, sym, of_apply, dif_pos p.2]
theorem eq_of_complex_lem_642 {G : ℕ} (v z : complexDef_360 G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end aux_sym_2832.aux_sym_5475.aux_sym_8961
