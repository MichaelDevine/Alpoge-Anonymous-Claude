module
public import Proofs.Measure.MeasurePolyMatrixDefs6
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2
import Proofs.Measure.MeasurableMeasureIntegrableLe61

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
  rw [aux_sym_4418]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aux_sym_6440.aux_sym_8603]
  · rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem nnreal_eq_of_i_sup_lem (aux_sym_8686 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.linearMapDef_4 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).linearMapDef_4 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [aux_sym_6440.aux_sym_8603, not_le.2 hb, AuxStruct26.Sub.aux_eq_lem_4588]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.aux_lem_23800 _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.aux_lem_23800 _).le_iff_le.1 ?_
  rw [← Sub.aux_eq_lem_2636, aux_sym_8686 m i (by omega), Sub.aux_sym_7480]

theorem nnreal_le_of_finset_i_sup_lem (aux_sym_8686 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.linearMapDef_4 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).linearMapDef_4 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.aux_eq_lem_13938 _).symm.le.trans (total ▸ sum_le_of_finset_lem_125 fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.aux_lem_23800 _).monotone_l inf_le_right).trans
      ((nnreal_eq_of_i_sup_lem aux_sym_8686 steps n hm).le.trans bot_le)
  · exact ((Sub.aux_lem_23800 _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem nnreal_le_lem_74 (aux_sym_4418 : ∀ m, Sub.linearMapDef_4 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).linearMapDef_4 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.aux_sym_366 (n * m : ℤ)).step a).linearMapDef_4 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [aux_sym_6440.aux_sym_3903]
  refine (le_inf (keep _ m) (((Sub.aux_lem_23800 _).monotone_l le_top).trans (nnreal_le_lem_30 aux_sym_4418 n m))).trans ?_
  convert aux_sym_6440.aux_le_lem_6193 x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end AuxNs6545
end aux_sym_10033
end aux_sym_4249
