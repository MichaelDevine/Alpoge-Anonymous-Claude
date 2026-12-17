module
public import Proofs.Polynomial.PolyComplexNorm4

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

open Polynomial aux_sym_5167.AuxNs6011

namespace AuxNs2253

theorem aux_eq_lem_2712 (r A : ℕ) : auxDef_898 r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold auxDef_898
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem aux_lt_lem_582 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < auxDef_898 r (A : ℝ) := by
  rw [aux_eq_lem_2712]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem aux_le_lem_9112 {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : auxDef_898 r (A : ℝ) ≤ 1 / 2 := by
  rw [aux_eq_lem_2712]
  have h_step_21241 : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have h_step_46257 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast h_step_21241
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end AuxNs2253

open AuxNs2253 in
theorem aux_lem_19984 (hS : AuxNs678) (h3 : AuxNs3649) (hW : finsetCardDef_23) : AuxNs2253 := by
  intro f H A hsep hr hH hL X
  have hC := hW (polyPrimeEvalDef_15 f) (auxDef_898 f.natDegree (A : ℝ)) (2 * H + 2) (auxDef_7264 f.natDegree H A)
    (aux_lt_lem_582 hr A) (aux_le_lem_9112 hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [aux_eq_lem_2712] at hC
  exact hC

end aux_sym_5167.AuxNs6011.AuxNs3439
