module
public import Proofs.NumberField.NumberFieldComputableCard2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_349

theorem aux_le_lem_9284 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have h_step_12413 : s ≤ s * w := le_mul_of_one_le_right hs hw
  have h_step_43083 : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) h_step_43083)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have aux_sym_10106 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have h_step_53920 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) h_step_53920
  have h_step_21241 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem aux_le_lem_10255 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have h_step_12727 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have h_step_46578 : 0 ≤ d * κ := by positivity
  have aux_sym_1374 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 h_step_46578
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h_step_21241 := mul_le_mul_of_nonneg_left h7 h0
  have h_step_256 := mul_le_mul_of_nonneg_left aux_sym_1374 h0
  have h_step_42554 := mul_nonneg h0 hS0
  nlinarith

theorem finset_sum_le_lem_11 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, aux_sym_4202 d κ (i + 1) ≤ aux_sym_4202 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : aux_sym_4202 d κ (j + 1 + 1) = 8 * d * aux_sym_4202 d κ (j + 1) := by unfold aux_sym_4202; ring
    have := Nat.le_mul_of_pos_left (aux_sym_4202 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem aux_le_lem_1517 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : aux_sym_4202 d κ i ≤ aux_sym_4202 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem aux_le_lem_10192 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ aux_sym_4202 d κ (j + 1) := by
  have := aux_le_lem_1517 hd κ (show 1 ≤ j + 1 by omega)
  rwa [aux_sym_4202, pow_one] at this

theorem aux_le_lem_9070 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ aux_sym_5822 d r s l m κ ∧ 50 * d ≤ aux_sym_5822 d r s l m κ ∧ ∀ j < d + 1, aux_sym_157 d s l m κ j ≤ aux_sym_5822 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := by unfold aux_sym_4230; positivity
  have h2 : 100 * d * r ^ 4 ≤ aux_sym_5822 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) ≤ aux_sym_5822 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (aux_le_lem_1517 hd κ hj.le)

theorem aux_eq_lem_15229 (d r s l m κ : ℕ) (ω : AuxStruct24 r → ℝ) {J : ℝ} (aux_sym_5952 : 0 < J) (j : ℕ) :
    aux_sym_9676 d r s l m κ (fun x => ω x / J) j = aux_sym_9676 d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [aux_sym_9676]; ring
  | succ j => simp only [aux_sym_9676, max_div_div_right aux_sym_5952.le]; ring

theorem aux_le_lem_7894 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : AuxStruct24 r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ aux_sym_9676 d r s l m κ ω j := by
  have h1 := h AuxStruct24.aux_decl_275
  have h2 := h AuxStruct24.aux_sym_3389
  have h3 := h AuxStruct24.aux_decl_274
  have h4 := h AuxStruct24.aux_sym_246
  have h5 := h AuxStruct24.c
  have aux_sym_10106 := h AuxStruct24.m
  have h7 : 0 ≤ max (ω AuxStruct24.a) (max (ω AuxStruct24.b) (ω AuxStruct24.c)) := (h AuxStruct24.a).trans (le_max_left _ _)
  have h_step_21241 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [aux_sym_9676]; positivity
  | succ j => simp only [aux_sym_9676]; positivity

theorem aux_le_lem_5011 (d t : ℕ) : 8 * d ≤ aux_sym_9056 d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold aux_sym_9056
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem aux_le_lem_7947 (s d t : ℕ) : 2 * s + 1 ≤ aux_sym_9989 s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold aux_sym_9989
  rw [mul_assoc]
  omega

end aux_sym_5167.aux_sym_349
