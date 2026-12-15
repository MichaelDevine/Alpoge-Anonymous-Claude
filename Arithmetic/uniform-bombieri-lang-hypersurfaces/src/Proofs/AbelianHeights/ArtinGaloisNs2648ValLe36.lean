import Mathlib
import Proofs.AbelianHeights.CInjExistsPred34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.C.ArtinGaloisNs2648
open Polynomial WeierstrassCurve.Affine

section Val

variable {towerBound : Type} [Field towerBound] (O : ValuationSubring towerBound)

theorem val_le_lem_36 (n : ℕ) : O.valuation (n : towerBound) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem combinatorics_graph_le_lem_3158 {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem abelian_heights_le_lem_1094 {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem abs_lt_lem_138 {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem val_lt_lem_230 {a b : towerBound} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem combinatorics_graph_iff_lem_358 {a b : towerBound} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact val_lt_lem_230 O hb ha

theorem tensor_liouville_le_lem_8 {a b : towerBound} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem artin_galois_le_of_nat_deg_lem {a : towerBound} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem norm_le_lem_10 {a b : towerBound} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem combinatorics_graph_le_lem_32 {a b : towerBound} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem log_le_lem_14 {a b : towerBound} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem abs_eq_lem_1150 {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem val_eq_lem_322 {n : ℕ} (h : O.valuation (2 * (n : towerBound)) = 1) :
    O.valuation (2 : towerBound) = 1 ∧ O.valuation (n : towerBound) = 1 := by
  have h2 : O.valuation (2 : towerBound) ≤ 1 := by simpa using val_le_lem_36 O 2
  rw [map_mul] at h
  refine ⟨abs_eq_lem_1150 O (val_le_lem_36 O n) h2 ?_, abs_eq_lem_1150 O h2 (val_le_lem_36 O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {towerBound : Type} [Field towerBound]

theorem val_le_lem_142 (l x : towerBound) : (f l).eval x = x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x := by
  simp only [f, polynomial_rings_le_lem_2, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring towerBound)

theorem val_le_lem_32 {l : towerBound} (hl : O.valuation l = 1) : O.valuation (polynomial_rings_le_lem_2 l) ≤ 1 := by
  simp only [polynomial_rings_le_lem_2]; rw [Valuation.map_neg]; exact log_le_lem_14 O (by simp) hl.le

theorem val_le_lem_24 {l x : towerBound} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [val_le_lem_142]
  exact log_le_lem_14 O (log_le_lem_14 O (artin_galois_le_of_nat_deg_lem O hx 3) (tensor_liouville_le_lem_8 O (val_le_lem_32 O hl) (artin_galois_le_of_nat_deg_lem O hx 2)))
    (tensor_liouville_le_lem_8 O hl.le hx)

theorem convex_measure_eq_of_zmod_lem_456 {l x : towerBound} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := val_le_lem_24 O hl hx
  by_contra coeff_ne_zero_of_val_lem
  have hlt := lt_of_le_of_ne hf coeff_ne_zero_of_val_lem
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply abelian_heights_le_lem_1094 O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : towerBound) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at coeff_ne_zero_of_val_lem
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (combinatorics_graph_le_lem_32 O hx hl.le) (fun e => coeff_ne_zero_of_val_lem (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact norm_le_lem_10 O (val_lt_lem_230 O hxl (log_le_lem_14 O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have h_step_hyp_8388 : O.valuation (x - 1) < 1 := lt_of_le_of_ne (combinatorics_graph_le_lem_32 O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact norm_le_lem_10 O hq (val_lt_lem_230 O h_step_hyp_8388 (log_le_lem_14 O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have h_ne_zero_hyp_2016 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact norm_le_lem_10 O (val_lt_lem_230 O h_ne_zero_hyp_2016 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem val_eq_lem_24 {l x : towerBound} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * polynomial_rings_le_lem_2 l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : towerBound) ^ 2 + 2 * polynomial_rings_le_lem_2 l * 1 + l = 1 - l := by simp only [polynomial_rings_le_lem_2]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * polynomial_rings_le_lem_2 l * l + l = -(l * (1 - l)) := by simp only [polynomial_rings_le_lem_2]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section CoreArithmeticNs2430

variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

omit [CharZero towerBound] [DecidableEq towerBound] in
theorem abelian_heights_eq_lem_246 (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ≠ 0) :
    V.absDef_186 T ^ 2 = (f l).eval (wittSubspaceDef_1026 T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.absDef_186, wittSubspaceDef_1026, val_le_lem_142]
    simp only [CoreArithmeticNs2748] at he
    linear_combination he

theorem abs_eq_zero_lem_298 {l : towerBound} (T : (CoreArithmeticNs2748 l).toAffine.Point) (h2 : 2 • T = 0) : V.absDef_186 T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.absDef_186]
    have hy' : y = -y := by simpa [negY, CoreArithmeticNs2748] using hy
    have h_step_hyp_55360 : (2 : towerBound) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h_step_hyp_55360).resolve_left two_ne_zero

omit [CharZero towerBound] [DecidableEq towerBound] in
theorem abelian_heights_eq_lem_1886 {l : towerBound} (S T : (CoreArithmeticNs2748 l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : wittSubspaceDef_1026 S = wittSubspaceDef_1026 T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [wittSubspaceDef_1026] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end CoreArithmeticNs2430

theorem abelian_heights_ne_zero_lem_282 (h3 : IsAbelianHeightsNeZeroPred54) : IsValNeZeroPred10 := by
  intro towerBound _ _ _ O l n hn h2n hl h1l T h_le_hyp_8126 hT
  have h_ne_zero_hyp_608 : l ≠ 0 := by rintro rfl; simp at hl
  have val_fld_1682 : l ≠ 1 := by rintro rfl; simp at h1l
  have h_eq_hyp_8526 := (val_eq_lem_322 O h2n).2
  have hx := h3 towerBound O.ValueGroup O.valuation l h_ne_zero_hyp_608 val_fld_1682 T n hn h_le_hyp_8126 hT
  rw [h_eq_hyp_8526, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, combinatorics_graph_le_lem_3158 O ?_⟩
  rw [← map_pow, abelian_heights_eq_lem_246 l T hT]
  exact val_le_lem_24 O hl hx

theorem abelian_heights_ne_zero_lem_126 (h3 : IsAbelianHeightsNeZeroPred54) (hd : IsAbelianHeightsNeZeroPred40) : IsValNeZeroPred16 := by
  intro towerBound _ _ _ O l n hn h2n hl h1l T h_le_hyp_8126 hT h_step_hyp_50432
  have h_ne_zero_hyp_608 : l ≠ 0 := by rintro rfl; simp at hl
  have val_fld_1682 : l ≠ 1 := by rintro rfl; simp at h1l
  have matrix_linear_eq_lem_4296 := (val_eq_lem_322 O h2n).1
  have hint := abelian_heights_ne_zero_lem_282 h3 towerBound O l n hn h2n hl h1l
  have h_step_hyp_16180 := (hint T h_le_hyp_8126 hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, h_le_hyp_8126, smul_zero]) h_step_hyp_50432).1
  obtain ⟨core_arithmetic_eq_zero_lem_46, hx2⟩ := hd towerBound l h_ne_zero_hyp_608 val_fld_1682 T hT h_step_hyp_50432
  have h_step_hyp_39748 : (4 : towerBound) * (f l).eval (wittSubspaceDef_1026 T) ≠ 0 := mul_ne_zero (by norm_num) core_arithmetic_eq_zero_lem_46
  have h4 : O.valuation (4 : towerBound) = 1 := by
    have e : (4 : towerBound) = 2 * 2 := by norm_num
    rw [e, map_mul, matrix_linear_eq_lem_4296, one_mul]
  have key : O.valuation ((wittSubspaceDef_1026 T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (wittSubspaceDef_1026 T)) := by
    have e : (wittSubspaceDef_1026 T ^ 2 - l) ^ 2 = wittSubspaceDef_1026 (2 • T) * (4 * (f l).eval (wittSubspaceDef_1026 T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ h_step_hyp_39748).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := convex_measure_eq_of_zmod_lem_456 O hl h1l h_step_hyp_16180 key
  rw [← abelian_heights_eq_lem_246 l T hT, map_pow] at hfu
  exact abs_lt_lem_138 O hfu (hint T h_le_hyp_8126 hT).2

theorem abelian_heights_ne_zero_lem_152 (h3 : IsAbelianHeightsNeZeroPred54) (hd : IsAbelianHeightsNeZeroPred40) (hs : IsAbelianHeightsNeZeroPred10) : IsValNeZeroPred8 := by
  intro towerBound _ _ _ O l n hn h2n hl h1l S T hnS h_le_hyp_8126 hS hT hST h_step_hyp_62878
  have h_ne_zero_hyp_608 : l ≠ 0 := by rintro rfl; simp at hl
  have val_fld_1682 : l ≠ 1 := by rintro rfl; simp at h1l
  have matrix_linear_eq_lem_4296 := (val_eq_lem_322 O h2n).1
  have hint := abelian_heights_ne_zero_lem_282 h3 towerBound O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have h_step_hyp_16180 := (hint T h_le_hyp_8126 hT).1
  have hp : S + T ≠ 0 := fun h => h_step_hyp_62878 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, h_le_hyp_8126, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, h_le_hyp_8126, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs towerBound l h_ne_zero_hyp_608 val_fld_1682 S T hS hT hST h_step_hyp_62878
  have h_eq_hyp_5436 : (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 =
      4 * (f l).eval (wittSubspaceDef_1026 T) + (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) *
        (2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) + 2 * wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T)) := by
    rw [hsum, val_le_lem_142]; ring
  have hsle : O.valuation (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ≤ 1 := combinatorics_graph_le_lem_32 O hxS h_step_hyp_16180
  have matrix_linear_eq_lem_7668 : O.valuation (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) ≤ 1 := log_le_lem_14 O hxp hxm
  have h1 : O.valuation (1 : towerBound) ≤ 1 := by simp
  have h_val_hyp_108 : O.valuation (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) ≤ 1 :=
    log_le_lem_14 O (log_le_lem_14 O (tensor_liouville_le_lem_8 O (by simpa using val_le_lem_36 O 3) (artin_galois_le_of_nat_deg_lem O h_step_hyp_16180 2))
      (tensor_liouville_le_lem_8 O (tensor_liouville_le_lem_8 O matrix_linear_eq_lem_4296.le (val_le_lem_32 O hl)) h_step_hyp_16180)) hl.le
  have h_step_hyp_3412 : O.valuation (2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) + 2 * wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T)) ≤ 1 :=
    log_le_lem_14 O (tensor_liouville_le_lem_8 O matrix_linear_eq_lem_4296.le h_val_hyp_108) (tensor_liouville_le_lem_8 O (tensor_liouville_le_lem_8 O matrix_linear_eq_lem_4296.le h_step_hyp_16180) hsle)
  by_contra coeff_ne_zero_of_val_lem
  have hslt : O.valuation (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) < 1 := lt_of_le_of_ne hsle coeff_ne_zero_of_val_lem
  by_cases h_step_hyp_50432 : 2 • T = 0
  · have core_arithmetic_eq_zero_lem_46 : (f l).eval (wittSubspaceDef_1026 T) = 0 := by
      rw [← abelian_heights_eq_lem_246 l T hT, abs_eq_zero_lem_298 T h_step_hyp_50432]; ring
    have hs0 : wittSubspaceDef_1026 S - wittSubspaceDef_1026 T ≠ 0 := fun h => by
      rcases abelian_heights_eq_lem_1886 S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, h_step_hyp_62878 h]
    have e2 : (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) =
        2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) + 2 * wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) := by
      have := h_eq_hyp_5436
      rw [core_arithmetic_eq_zero_lem_46, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have matrix_linear_eq_lem_9940 : 2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) =
        (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) - 2 * wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l)) < 1 := by
      rw [matrix_linear_eq_lem_9940]
      exact norm_le_lem_10 O (combinatorics_graph_iff_lem_358 O matrix_linear_eq_lem_7668 hslt) (combinatorics_graph_iff_lem_358 O (tensor_liouville_le_lem_8 O matrix_linear_eq_lem_4296.le h_step_hyp_16180) hslt)
    rw [map_mul, matrix_linear_eq_lem_4296, one_mul, val_eq_lem_24 O hl h1l core_arithmetic_eq_zero_lem_46] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (wittSubspaceDef_1026 T)) = 1 := by
      rw [← abelian_heights_eq_lem_246 l T hT, map_pow, abelian_heights_ne_zero_lem_126 h3 hd towerBound O l n hn h2n hl h1l T h_le_hyp_8126 hT h_step_hyp_50432, one_pow]
    have h4 : O.valuation (4 : towerBound) = 1 := by
      have e : (4 : towerBound) = 2 * 2 := by norm_num
      rw [e, map_mul, matrix_linear_eq_lem_4296, one_mul]
    have matrix_linear_eq_lem_662 : 4 * (f l).eval (wittSubspaceDef_1026 T) = (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 -
        (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) *
          (2 * (3 * wittSubspaceDef_1026 T ^ 2 + 2 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 T + l) + 2 * wittSubspaceDef_1026 T * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T)) := by
      rw [h_eq_hyp_5436]; ring
    have hlt : O.valuation (4 * (f l).eval (wittSubspaceDef_1026 T)) < 1 := by
      rw [matrix_linear_eq_lem_662]
      refine norm_le_lem_10 O (combinatorics_graph_iff_lem_358 O matrix_linear_eq_lem_7668 ?_) (val_lt_lem_230 O hslt h_step_hyp_3412)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end AbelianHeightsNs446.C.ArtinGaloisNs2648
