module

public import Proofs.Measure.MeasurePrimeEventually5
import Proofs.Prime.PrimeLogSqrt3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_2357
open aux_sym_4249 aux_sym_4249.aux_sym_1256

class AuxNs34 where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  fld_2147 : m + 4 ≤ al
  fld_299 : 530 ≤ be
def AuxNs34.T [K : AuxNs34] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def aux_decl_268 [K : AuxNs34] (_s : Sc) : ℝ := K.t
def aux_sym_36 [AuxNs34] (s : Sc) : ℝ := (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2
def aux_sym_5656 [AuxNs34] (s : Sc) (a : ℕ) : ℝ := (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ a
def aux_sym_7793 [AuxNs34] (s : Sc) (r : ℕ) : ℝ≥0 := ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r).toNNReal
def aux_sym_2730 [AuxNs34] (s : Sc) (κ : ℕ) : ℕ := ⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ⌉₊
def AuxNs34.AuxNs149 [K : AuxNs34] (s : Sc) : Prop := AuxNs34.T ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ∧ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧ Real.log s.J ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)
def aux_decl_282 [AuxNs34] : Filter Sc := 𝓟 {s | AuxNs34.AuxNs149 s}
class aux_sym_5701 [K : AuxNs34] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : AuxNs34]

theorem eventually_iff_lem_15 {p : Sc → Prop} : (∀ᶠ s in aux_decl_282, p s) ↔ ∀ s : Sc, AuxNs34.AuxNs149 s → p s := eventually_principal
theorem aux_sym_4649 : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem aux_lem_22749 {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ AuxNs34.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_4649 (by norm_num)) (by norm_num))
theorem aux_le_lem_720 {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ AuxNs34.T := aux_lem_22749 (by linarith [aux_sym_4649 (K := K)])

theorem aux_sym_326 {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.fld_2147 K.fld_299

section Sites
variable (x : ℝ) [hx : aux_sym_5701 x]
theorem aux_le_lem_3223 : x ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_4433 : 2 * x ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_2224 : 4 * x ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_3900 : 8 * x ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_2362 : 6 + 6 * x ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_3697 : 3 * x + 1 ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_7790 : 2 * x + 2 ≤ AuxNs34.T := aux_lem_22749 (by linarith [hx.le, aux_sym_4649 (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : aux_sym_5701 (n : ℝ)]
theorem aux_le_lem_10615 : (n : ℝ) + 1 ≤ AuxNs34.T := aux_lem_22749 (by linarith [hn.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_4963 : 1600 * ((n : ℝ) + 1) ≤ AuxNs34.T := aux_lem_22749 (by linarith [hn.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_5657 : (928 * √(n : ℝ)) ^ 2 ≤ AuxNs34.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact aux_lem_22749 (by linarith [hn.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_8355 : 2 * √((n : ℝ) + 1) ≤ AuxNs34.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact aux_lem_22749 (by linarith [hn.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_3090 : 768 * √(n : ℝ) ≤ AuxNs34.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact aux_lem_22749 (by linarith [hn.le, aux_sym_4649 (K := K)])
theorem aux_le_lem_728 (x : ℝ) [hx : aux_sym_5701 x] : 4 * n * x ≤ AuxNs34.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold AuxNs34.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : aux_sym_5701 (C₀ : ℝ)]
theorem aux_sym_10604 {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ AuxNs34.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ AuxNs34.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem aux_le_lem_2419 {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ AuxNs34.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact aux_sym_10604 n C₀ (by linarith) (by positivity) (by linarith)
theorem aux_le_lem_7121 {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ AuxNs34.T := by
  refine le_trans ?_ (aux_le_lem_2419 n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem aux_le_lem_7295 : (n : ℝ) * (C₀ + 1) ≤ AuxNs34.T :=
  aux_sym_10604 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem aux_le_lem_9426 : ((n : ℝ) + 4) * C₀ + 21 ≤ AuxNs34.T :=
  (one_mul _).symm.trans_le (aux_sym_10604 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem aux_le_lem_2057 : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ AuxNs34.T :=
  aux_sym_10604 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem aux_le_lem_315 : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ AuxNs34.T :=
  aux_sym_10604 n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem AuxNs34.AuxNs149.aux_le_lem_3895 {s : Sc} (h : AuxNs34.AuxNs149 s) {a : ℕ} (ha : a ≤ K.al) : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((aux_le_lem_720 (by norm_num)).trans h.1) ha).trans h.2.1
theorem AuxNs34.AuxNs149.aux_sym_501 {s : Sc} (h : AuxNs34.AuxNs149 s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.aux_le_lem_3895 (Nat.zero_le _)) ha).trans h.2.2.1
theorem eventually_lem_3 : ∀ᶠ s : Sc in aux_decl_282, AuxNs34.AuxNs149 s := eventually_iff_lem_15.2 fun _ h => h
theorem eventually_log_le_lem_5 : ∀ᶠ s : Sc in aux_decl_282, Real.log s.J ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := eventually_lem_3.mono fun _ h => h.2.2.2
theorem aux_lem_1510 (c : ℝ) (hc : c ≤ AuxNs34.T) : ∀ᶠ s : Sc in aux_decl_282, c ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := eventually_lem_3.mono fun _ h => hc.trans h.1
theorem aux_lem_28924 (c : ℝ) (a : ℕ) (hT : c ≤ AuxNs34.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in aux_decl_282, c * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a ≤ s.lam := by
  filter_upwards [aux_lem_1510 c hT, aux_lem_1510 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_lem_3] with s hc h0 h
  calc c * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a := by gcongr
    _ = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.aux_le_lem_3895 ha
theorem eventually_le_lem_19 (c : ℝ) (hT : c ≤ AuxNs34.T) : ∀ᶠ s : Sc in aux_decl_282, c ≤ s.lam := by simpa using aux_lem_28924 c 0 hT (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
theorem eventually_le_lem_51 (c : ℝ) (a : ℕ) (hT : c ≤ AuxNs34.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in aux_decl_282, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_lem_19 c hT, eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_lem_3] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.aux_sym_501 ha
theorem eventually_le_lem_14 (c : ℝ) (hT : c ≤ AuxNs34.T) : ∀ᶠ s : Sc in aux_decl_282, c ≤ s.J := by simpa using eventually_le_lem_51 c 0 hT (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
theorem eventually_lem_13 : ∀ᶠ s : Sc in aux_decl_282, 2 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ∧ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [aux_lem_1510 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_lem_3] with s h2 h
  exact ⟨h2, by simpa using h.aux_le_lem_3895 (a := 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)), by simpa using h.aux_sym_501 (a := 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))⟩
theorem eventually_le_lem_49 (n : ℕ) [hn : aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_decl_282, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [eventually_lem_13, eventually_lem_3] with s ⟨h2, _, aux_sym_5952⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.aux_le_lem_3895 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))).trans aux_sym_5952)
omit K in
private theorem aux_le_lem_1269 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_le_lem_54 (c : ℝ) (b a : ℕ) (hT : c ≤ AuxNs34.T) : ∀ᶠ s : Sc in aux_decl_282, c * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ b * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + b + 1) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  filter_upwards [aux_lem_1510 c hT, aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hc h1
  exact aux_le_lem_1269 (one_pos.trans_le h1) hc b a
theorem eventually_le_lem_50 (c : ℝ) (b a : ℕ) (hT : c ≤ AuxNs34.T) : ∀ᶠ s : Sc in aux_decl_282, c * s.lam ^ b * s.aux_sym_1530 (a + b + 1) ≤ s.aux_sym_1530 a := by
  filter_upwards [eventually_le_lem_19 c hT, eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hc h1
  exact aux_le_lem_1269 (one_pos.trans_le h1) hc b a
theorem eventually_le_lem_48 (c : ℝ) (a : ℕ) (hT : c ≤ AuxNs34.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in aux_decl_282, c * s.aux_sym_1530 1 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  filter_upwards [aux_lem_28924 c a hT ha, aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hc ht hl
  have aux_sym_7163 : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a := by positivity
  rw [Sc.aux_sym_1530, aux_sym_5167.aux_sym_2357.aux_sym_5656, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) aux_sym_7163, one_mul]
  exact hc
theorem eventually_le_lem_59 (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in aux_decl_282, 1 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam := by
  filter_upwards [aux_lem_28924 1 a (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) ha, aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hc ht
  rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_lt_lem_7 : ∀ᶠ s : Sc in aux_decl_282, (∀ a, 0 < (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) ∧ Antitone (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) ∧ (∀ a, 0 < s.aux_sym_1530 a) ∧ Antitone s.aux_sym_1530 := by
  filter_upwards [aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; positivity, fun a b hab => ?_, fun a => by unfold Sc.aux_sym_1530; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem eventually_le_lem_39 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_decl_282, 20 ≤ s.AuxNs4597 n C₀ ∧
    s.AuxNs4597 n C₀ ≤ ((n + 4) * C₀ + 21) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)), eventually_le_lem_49 n, eventually_log_le_lem_5, eventually_le_lem_14 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h2 hn h_step_53267 h3
  set N := (n + 4) * C₀ + 20 with hN
  have aux_sym_5952 : 0 < s.J := by linarith
  have h_step_20789 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have aux_sym_8976 : s.J ^ N ≤ s.aux_sym_363 n C₀ := Nat.le_ceil _
  have aux_sym_10764 : (s.aux_sym_363 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.aux_sym_363 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ aux_sym_8976⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le aux_sym_5952).2 (by linarith [Real.exp_one_lt_d9])
    have h_step_10644 : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := h_step_10644.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.AuxNs4597 n C₀ := Real.log_le_log (by positivity) aux_sym_8976
  · calc s.AuxNs4597 n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) aux_sym_10764
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := mul_le_mul_of_nonneg_left h_step_53267 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_le_lem_9 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, s.J ^ 9 ≤ aux_sym_8061 C₀ s.J := by
  filter_upwards [eventually_le_lem_14 (361 ^ 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_5952
  have h1 : 1 ≤ s.J := le_trans (by norm_num) aux_sym_5952
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : AuxStruct286.primeFinsetDef_8 m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast aux_sym_1386)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast aux_sym_5010
    linarith
  have h_step_5714 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (AuxStruct286.card_le_lem_62 aux_sym_5952 h_step_5714).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_lt_lem_8 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, 0 < aux_sym_8061 C₀ s.J := by
  filter_upwards [eventually_le_lem_9 h, eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end aux_sym_5167.aux_sym_2357
