import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.C.AuxNs5764
open Polynomial WeierstrassCurve.Affine

section Val

variable {aux_sym_1797 : Type} [Field aux_sym_1797] (O : ValuationSubring aux_sym_1797)

theorem aux_le_lem_1794 (n : ℕ) : O.valuation (n : aux_sym_1797) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem aux_le_lem_10585 {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem aux_lt_lem_1248 {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem aux_eq_lem_3949 {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem aux_lt_lem_1035 {a b : aux_sym_1797} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem aux_lem_23811 {a b : aux_sym_1797} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact aux_lt_lem_1035 O hb ha

theorem aux_sym_351 {a b : aux_sym_1797} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem aux_sym_32 {a : aux_sym_1797} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem aux_lt_lem_20 {a b : aux_sym_1797} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem aux_lem_490 {a b : aux_sym_1797} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem aux_sym_266 {a b : aux_sym_1797} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem aux_eq_lem_12372 {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem aux_eq_lem_11252 {n : ℕ} (h : O.valuation (2 * (n : aux_sym_1797)) = 1) :
    O.valuation (2 : aux_sym_1797) = 1 ∧ O.valuation (n : aux_sym_1797) = 1 := by
  have h2 : O.valuation (2 : aux_sym_1797) ≤ 1 := by simpa using aux_le_lem_1794 O 2
  rw [map_mul] at h
  refine ⟨aux_eq_lem_12372 O (aux_le_lem_1794 O n) h2 ?_, aux_eq_lem_12372 O h2 (aux_le_lem_1794 O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {aux_sym_1797 : Type} [Field aux_sym_1797]

theorem eval_eq_lem_69 (l x : aux_sym_1797) : (f l).eval x = x ^ 3 + aux_decl_67 l * x ^ 2 + l * x := by
  simp only [f, aux_decl_67, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring aux_sym_1797)

theorem aux_le_lem_1190 {l : aux_sym_1797} (hl : O.valuation l = 1) : O.valuation (aux_decl_67 l) ≤ 1 := by
  simp only [aux_decl_67]; rw [Valuation.map_neg]; exact aux_sym_266 O (by simp) hl.le

theorem aux_sym_1246 {l x : aux_sym_1797} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [eval_eq_lem_69]
  exact aux_sym_266 O (aux_sym_266 O (aux_sym_32 O hx 3) (aux_sym_351 O (aux_le_lem_1190 O hl) (aux_sym_32 O hx 2)))
    (aux_sym_351 O hl.le hx)

theorem aux_lem_22668 {l x : aux_sym_1797} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := aux_sym_1246 O hl hx
  by_contra aux_sym_8036
  have hlt := lt_of_le_of_ne hf aux_sym_8036
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply aux_lt_lem_1248 O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : aux_sym_1797) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at aux_sym_8036
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (aux_lem_490 O hx hl.le) (fun e => aux_sym_8036 (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact aux_lt_lem_20 O (aux_lt_lem_1035 O hxl (aux_sym_266 O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have h_step_7377 : O.valuation (x - 1) < 1 := lt_of_le_of_ne (aux_lem_490 O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact aux_lt_lem_20 O hq (aux_lt_lem_1035 O h_step_7377 (aux_sym_266 O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have h_step_54125 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact aux_lt_lem_20 O (aux_lt_lem_1035 O h_step_54125 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem eq_of_eval_lem_2 {l x : aux_sym_1797} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * aux_decl_67 l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : aux_sym_1797) ^ 2 + 2 * aux_decl_67 l * 1 + l = 1 - l := by simp only [aux_decl_67]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * aux_decl_67 l * l + l = -(l * (1 - l)) := by simp only [aux_decl_67]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section AuxStruct209

variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

omit [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] in
theorem eval_eq_lem_12 (l : aux_sym_1797) (T : (aux_sym_7379 l).toAffine.Point) (hT : T ≠ 0) :
    V.aux_sym_3429 T ^ 2 = (f l).eval (aux_sym_10735 T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.aux_sym_3429, aux_sym_10735, eval_eq_lem_69]
    simp only [aux_sym_7379] at he
    linear_combination he

theorem aux_eq_zero_lem_1404 {l : aux_sym_1797} (T : (aux_sym_7379 l).toAffine.Point) (h2 : 2 • T = 0) : V.aux_sym_3429 T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.aux_sym_3429]
    have hy' : y = -y := by simpa [negY, aux_sym_7379] using hy
    have h_step_49017 : (2 : aux_sym_1797) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h_step_49017).resolve_left two_ne_zero

omit [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] in
theorem aux_sym_6481 {l : aux_sym_1797} (S T : (aux_sym_7379 l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : aux_sym_10735 S = aux_sym_10735 T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [aux_sym_10735] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end AuxStruct209

theorem aux_lem_23364 (h3 : valuationDef_19) : auxDef_10903 := by
  intro aux_sym_1797 _ _ _ O l n hn h2n hl h1l T h_step_29166 hT
  have h_step_17229 : l ≠ 0 := by rintro rfl; simp at hl
  have aux_sym_2961 : l ≠ 1 := by rintro rfl; simp at h1l
  have h_step_48820 := (aux_eq_lem_11252 O h2n).2
  have hx := h3 aux_sym_1797 O.ValueGroup O.valuation l h_step_17229 aux_sym_2961 T n hn h_step_29166 hT
  rw [h_step_48820, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, aux_le_lem_10585 O ?_⟩
  rw [← map_pow, eval_eq_lem_12 l T hT]
  exact aux_sym_1246 O hl hx

theorem aux_lem_11950 (h3 : valuationDef_19) (hd : evalDef_12) : auxDef_14119 := by
  intro aux_sym_1797 _ _ _ O l n hn h2n hl h1l T h_step_29166 hT h_step_44630
  have h_step_17229 : l ≠ 0 := by rintro rfl; simp at hl
  have aux_sym_2961 : l ≠ 1 := by rintro rfl; simp at h1l
  have aux_sym_3543 := (aux_eq_lem_11252 O h2n).1
  have hint := aux_lem_23364 h3 aux_sym_1797 O l n hn h2n hl h1l
  have h_step_14262 := (hint T h_step_29166 hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, h_step_29166, smul_zero]) h_step_44630).1
  obtain ⟨aux_sym_706, hx2⟩ := hd aux_sym_1797 l h_step_17229 aux_sym_2961 T hT h_step_44630
  have h_step_35100 : (4 : aux_sym_1797) * (f l).eval (aux_sym_10735 T) ≠ 0 := mul_ne_zero (by norm_num) aux_sym_706
  have h4 : O.valuation (4 : aux_sym_1797) = 1 := by
    have e : (4 : aux_sym_1797) = 2 * 2 := by norm_num
    rw [e, map_mul, aux_sym_3543, one_mul]
  have key : O.valuation ((aux_sym_10735 T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (aux_sym_10735 T)) := by
    have e : (aux_sym_10735 T ^ 2 - l) ^ 2 = aux_sym_10735 (2 • T) * (4 * (f l).eval (aux_sym_10735 T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ h_step_35100).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := aux_lem_22668 O hl h1l h_step_14262 key
  rw [← eval_eq_lem_12 l T hT, map_pow] at hfu
  exact aux_eq_lem_3949 O hfu (hint T h_step_29166 hT).2

theorem aux_lem_13641 (h3 : valuationDef_19) (hd : evalDef_12) (hs : auxDef_1944) : auxDef_10434 := by
  intro aux_sym_1797 _ _ _ O l n hn h2n hl h1l S T hnS h_step_29166 hS hT hST h_step_55662
  have h_step_17229 : l ≠ 0 := by rintro rfl; simp at hl
  have aux_sym_2961 : l ≠ 1 := by rintro rfl; simp at h1l
  have aux_sym_3543 := (aux_eq_lem_11252 O h2n).1
  have hint := aux_lem_23364 h3 aux_sym_1797 O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have h_step_14262 := (hint T h_step_29166 hT).1
  have hp : S + T ≠ 0 := fun h => h_step_55662 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, h_step_29166, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, h_step_29166, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs aux_sym_1797 l h_step_17229 aux_sym_2961 S T hS hT hST h_step_55662
  have h_step_31321 : (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 =
      4 * (f l).eval (aux_sym_10735 T) + (aux_sym_10735 S - aux_sym_10735 T) *
        (2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) + 2 * aux_sym_10735 T * (aux_sym_10735 S - aux_sym_10735 T)) := by
    rw [hsum, eval_eq_lem_69]; ring
  have hsle : O.valuation (aux_sym_10735 S - aux_sym_10735 T) ≤ 1 := aux_lem_490 O hxS h_step_14262
  have aux_sym_6094 : O.valuation (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) ≤ 1 := aux_sym_266 O hxp hxm
  have h1 : O.valuation (1 : aux_sym_1797) ≤ 1 := by simp
  have h_step_19090 : O.valuation (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) ≤ 1 :=
    aux_sym_266 O (aux_sym_266 O (aux_sym_351 O (by simpa using aux_le_lem_1794 O 3) (aux_sym_32 O h_step_14262 2))
      (aux_sym_351 O (aux_sym_351 O aux_sym_3543.le (aux_le_lem_1190 O hl)) h_step_14262)) hl.le
  have h_step_2978 : O.valuation (2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) + 2 * aux_sym_10735 T * (aux_sym_10735 S - aux_sym_10735 T)) ≤ 1 :=
    aux_sym_266 O (aux_sym_351 O aux_sym_3543.le h_step_19090) (aux_sym_351 O (aux_sym_351 O aux_sym_3543.le h_step_14262) hsle)
  by_contra aux_sym_8036
  have hslt : O.valuation (aux_sym_10735 S - aux_sym_10735 T) < 1 := lt_of_le_of_ne hsle aux_sym_8036
  by_cases h_step_44630 : 2 • T = 0
  · have aux_sym_706 : (f l).eval (aux_sym_10735 T) = 0 := by
      rw [← eval_eq_lem_12 l T hT, aux_eq_zero_lem_1404 T h_step_44630]; ring
    have hs0 : aux_sym_10735 S - aux_sym_10735 T ≠ 0 := fun h => by
      rcases aux_sym_6481 S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, h_step_55662 h]
    have e2 : (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) =
        2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) + 2 * aux_sym_10735 T * (aux_sym_10735 S - aux_sym_10735 T) := by
      have := h_step_31321
      rw [aux_sym_706, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have aux_sym_7858 : 2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) =
        (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) - 2 * aux_sym_10735 T * (aux_sym_10735 S - aux_sym_10735 T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l)) < 1 := by
      rw [aux_sym_7858]
      exact aux_lt_lem_20 O (aux_lem_23811 O aux_sym_6094 hslt) (aux_lem_23811 O (aux_sym_351 O aux_sym_3543.le h_step_14262) hslt)
    rw [map_mul, aux_sym_3543, one_mul, eq_of_eval_lem_2 O hl h1l aux_sym_706] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (aux_sym_10735 T)) = 1 := by
      rw [← eval_eq_lem_12 l T hT, map_pow, aux_lem_11950 h3 hd aux_sym_1797 O l n hn h2n hl h1l T h_step_29166 hT h_step_44630, one_pow]
    have h4 : O.valuation (4 : aux_sym_1797) = 1 := by
      have e : (4 : aux_sym_1797) = 2 * 2 := by norm_num
      rw [e, map_mul, aux_sym_3543, one_mul]
    have aux_sym_755 : 4 * (f l).eval (aux_sym_10735 T) = (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) * (aux_sym_10735 S - aux_sym_10735 T) ^ 2 -
        (aux_sym_10735 S - aux_sym_10735 T) *
          (2 * (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T + l) + 2 * aux_sym_10735 T * (aux_sym_10735 S - aux_sym_10735 T)) := by
      rw [h_step_31321]; ring
    have hlt : O.valuation (4 * (f l).eval (aux_sym_10735 T)) < 1 := by
      rw [aux_sym_755]
      refine aux_lt_lem_20 O (aux_lem_23811 O aux_sym_6094 ?_) (aux_lt_lem_1035 O hslt h_step_2978)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end aux_sym_8266.C.AuxNs5764
