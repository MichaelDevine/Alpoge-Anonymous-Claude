module
public import Proofs.Polynomial.PolyPowerSeriesPrime

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
namespace AuxNs6629
open Polynomial

variable {L : Type} [Field L]

theorem eq_of_poly_lem_183 (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_eval_eq_of_poly_lem_6 (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [eq_of_poly_lem_183, comp_C_mul_X_coeff, taylor_coeff]

theorem eval_eq_of_poly_lem_9 (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem eval_eq_of_poly_lem_13 (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end AuxNs6629

open Polynomial AuxNs6629 in
theorem aux_lem_15126 : AuxNs6629 := by
  intro L _ w g x a hx hax h_step_42453
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [eval_eq_of_poly_lem_13, hx], ?_, ?_, ?_, coeff_eval_eq_of_poly_lem_6 g a (x - a)⟩
  · rw [eval_eq_of_poly_lem_9]
    congr 2
    ring
  · intro h
    have := h_step_42453 x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [eval_eq_of_poly_lem_9] at hb
    have aux_sym_9539 : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := h_step_42453 _ aux_sym_9539
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
