module

public import Proofs.Measure.MeasurePolyMatrixDefs
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs6545
open AuxStruct26 AuxStruct26.Sub
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Cells
variable {c : AuxNs66 M} {π : ℤ → M.toAuxStruct26.subalgebraDef_25}

theorem nnreal_le_lem_30 (aux_sym_4418 : ∀ m, Sub.linearMapDef_4 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.linearMapDef_4 (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aux_sym_6440.aux_sym_8603]
  · rw [aux_sym_4418, aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem nnreal_eq_of_i_sup_lem (aux_sym_8686 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.linearMapDef_4 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).linearMapDef_4 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, aux_sym_10020.zero_smul', aux_sym_6440.aux_eq_lem_274, aux_sym_6440.aux_eq_lem_3421 (by simpa using hb), Sub.aux_eq_lem_4588]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [aux_sym_6440.aux_sym_10291 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, aux_sym_3844.i_sup_eq_lem_75]
    refine iSup_eq_bot.2 fun i => ?_
    rw [aux_sym_3844.i_sup_eq_lem_75]
    exact iSup_eq_bot.2 fun hi => by rw [← aux_eq_lem_2636, aux_sym_8686 m i (lt.trans_le hi).ne, aux_sym_7480]

theorem nnreal_le_of_finset_i_sup_lem (aux_sym_8686 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.linearMapDef_4 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).linearMapDef_4 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← aux_eq_lem_13938 (x.step a ⊓ _), ← total]
  refine sum_le_of_finset_lem_125 fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (aux_le_lem_3456 _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (aux_le_lem_3456 _ inf_le_right).trans ((nnreal_eq_of_i_sup_lem aux_sym_8686 steps n hb).trans_le bot_le)

theorem nnreal_le_lem_74 (aux_sym_4418 : ∀ m, Sub.linearMapDef_4 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).linearMapDef_4 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.aux_sym_366 (n * m : ℤ)).step a).linearMapDef_4 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := aux_sym_6440.aux_le_lem_6193 x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [aux_sym_6440.aux_sym_3903, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((aux_le_lem_3456 _ le_top).trans (nnreal_le_lem_30 aux_sym_4418 n m))).trans box
end Cells

end AuxNs6545
end aux_sym_10033
end aux_sym_4249
