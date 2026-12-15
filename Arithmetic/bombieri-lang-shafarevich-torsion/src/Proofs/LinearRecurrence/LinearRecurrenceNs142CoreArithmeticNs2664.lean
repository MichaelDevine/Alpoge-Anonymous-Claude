import Proofs.LinearRecurrence.ArtinGaloisNs1542ComputableIff18

namespace LinearRecurrenceNs142

open Complex ComplexConjugate

def CoreArithmeticNs2664 {A : Type} [Primcodable A] (f : A → ℂ) : Prop :=
  ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - ((q (a, n)).1.1 + (q (a, n)).1.2 * I) / ((q (a, n)).2 + 1)‖ ≤ 1 / 2 ^ n

variable {A B : Type} [Primcodable A] [Primcodable B] {f g : A → ℂ}

noncomputable def linearRecurrenceDef_118 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

def linearRecurrenceDef_136 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * (t.2 + 1) + t.1.1 * (s.2 + 1), s.1.2 * (t.2 + 1) + t.1.2 * (s.2 + 1)),
    s.2 * t.2 + s.2 + t.2)

def linearRecurrenceDef_216 (s t : (ℤ × ℤ) × ℕ) : (ℤ × ℤ) × ℕ :=
  ((s.1.1 * t.1.1 - s.1.2 * t.1.2, s.1.1 * t.1.2 + s.1.2 * t.1.1), s.2 * t.2 + s.2 + t.2)

def computableDef_16 (t : (ℤ × ℤ) × ℕ) : ℕ := t.1.1.natAbs + t.1.2.natAbs

@[fun_prop] theorem computable_eq_lem_312 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => linearRecurrenceDef_136 (s a) (t a) := by
  unfold linearRecurrenceDef_136
  fun_prop

@[fun_prop] theorem computable_eq_lem_932 {s t : A → (ℤ × ℤ) × ℕ} (hs : Computable s) (ht : Computable t) :
    Computable fun a => linearRecurrenceDef_216 (s a) (t a) := by
  unfold linearRecurrenceDef_216
  fun_prop

@[fun_prop] theorem computable_eq_lem_526 {s : A → (ℤ × ℤ) × ℕ} (hs : Computable s) :
    Computable fun a => computableDef_16 (s a) := by
  unfold computableDef_16
  fun_prop

theorem linear_recurrence_eq_lem_274 (s t : ℕ) : ((s * t + s + t : ℕ) : ℂ) + 1 = (s + 1) * (t + 1) := by
  push_cast
  ring

theorem linear_recurrence_eq_lem_584 (s t : (ℤ × ℤ) × ℕ) : linearRecurrenceDef_118 (linearRecurrenceDef_136 s t) = linearRecurrenceDef_118 s + linearRecurrenceDef_118 t := by
  have := Nat.cast_add_one_ne_zero (R := ℂ) s.2
  have := Nat.cast_add_one_ne_zero (R := ℂ) t.2
  simp only [linearRecurrenceDef_118, linearRecurrenceDef_136, linear_recurrence_eq_lem_274]
  push_cast
  field_simp
  ring

theorem linear_recurrence_eq_lem_350 (s t : (ℤ × ℤ) × ℕ) : linearRecurrenceDef_118 (linearRecurrenceDef_216 s t) = linearRecurrenceDef_118 s * linearRecurrenceDef_118 t := by
  simp only [linearRecurrenceDef_118, linearRecurrenceDef_216, linear_recurrence_eq_lem_274]
  rw [div_mul_div_comm]
  congr 1
  push_cast
  linear_combination (-(s.1.2 * t.1.2 : ℂ)) * I_mul_I

theorem linear_recurrence_eq_lem_456 (t : (ℤ × ℤ) × ℕ) : (linearRecurrenceDef_118 t).re = t.1.1 / (t.2 + 1) := by
  rw [linearRecurrenceDef_118, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_re]
  simp

theorem norm_le_lem_200 (t : (ℤ × ℤ) × ℕ) : (linearRecurrenceDef_118 t).im = t.1.2 / (t.2 + 1) := by
  rw [linearRecurrenceDef_118, show (t.2 + 1 : ℂ) = ((t.2 + 1 : ℝ) : ℂ) by simp, div_ofReal_im]
  simp

theorem norm_abs_le_lem_142 (t : (ℤ × ℤ) × ℕ) : ‖linearRecurrenceDef_118 t‖ ≤ computableDef_16 t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have : (1 : ℝ) ≤ |(t.2 : ℝ) + 1| := by
    rw [abs_of_pos (by positivity)]
    simp
  simp only [linear_recurrence_eq_lem_456, norm_le_lem_200, abs_div, computableDef_16, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  exact add_le_add (div_le_self (abs_nonneg _) this) (div_le_self (abs_nonneg _) this)

theorem norm_exists_lem_20 (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ t, ‖z - linearRecurrenceDef_118 t‖ < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos h)
  have u : ∀ x : ℝ, |x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1)| ≤ 1 / (k + 1) := fun x => by
    have linear_recurrence_eq_lem_476 : (0 : ℝ) < k + 1 := by positivity
    rw [show x - (⌊x * (k + 1)⌋ : ℝ) / (k + 1) = Int.fract (x * (k + 1)) / (k + 1) by
      rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) linear_recurrence_eq_lem_476.le)]
    exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le linear_recurrence_eq_lem_476.le
  refine ⟨((⌊z.re * (k + 1)⌋, ⌊z.im * (k + 1)⌋), k), (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [sub_re, sub_im, linear_recurrence_eq_lem_456, norm_le_lem_200]
  linarith [u z.re, u z.im]

theorem computable_norm_le_lem_2 : CoreArithmeticNs2664 f ↔ ∃ q : A × ℕ → (ℤ × ℤ) × ℕ, Computable q ∧
    ∀ a n, ‖f a - linearRecurrenceDef_118 (q (a, n))‖ ≤ 1 / 2 ^ n := Iff.rfl

theorem linear_recurrence_prop_of_computable_norm_lem {q : A × ℕ → (ℤ × ℤ) × ℕ} {c : A → ℕ} (hq : Computable q) (hc : Computable c)
    (h : ∀ a n, ‖f a - linearRecurrenceDef_118 (q (a, n))‖ ≤ c a / 2 ^ n) : CoreArithmeticNs2664 f := by
  refine computable_norm_le_lem_2.2 ⟨fun x => q (x.1, x.2 + c x.1), by fun_prop, fun a n => (h a _).trans ?_⟩
  have : (c a : ℝ) ≤ 2 ^ c a := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem linear_recurrence_lt_of_computable_lem_2 {t : A → (ℤ × ℤ) × ℕ} (h : Computable t) : CoreArithmeticNs2664 fun a => linearRecurrenceDef_118 (t a) :=
  computable_norm_le_lem_2.2 ⟨fun x => t x.1, by fun_prop, fun a n => by simp⟩

theorem linear_recurrence_lt_lem_4 (h : CoreArithmeticNs2664 f) : REPred fun a => 0 < (f a).re := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine (ArtinGaloisNs1542.linear_recurrence_exists_of_computable_lem_4 (q := fun x => (q x).2 + 1 < (q x).1.1.toNat * 2 ^ x.2)
    (LinearRecurrenceNatNs8.computable_lt_lem_8 (by fun_prop) (by fun_prop))).of_eq fun x => ?_
  have e : ∀ n, (q (x, n)).2 + 1 < (q (x, n)).1.1.toNat * 2 ^ n ↔
      1 / 2 ^ n < (linearRecurrenceDef_118 (q (x, n))).re := fun n => by
    rw [linear_recurrence_eq_lem_456, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    generalize (q (x, n)).1.1 = z
    generalize (q (x, n)).2 = k
    rcases le_total 0 z with c | c
    · lift z to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast]
      norm_cast
    · refine iff_of_false (by simp [Int.toNat_eq_zero.2 c]) (not_lt.2 ?_)
      have : (z : ℝ) ≤ 0 := by exact_mod_cast c
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (by positivity)
  have u : ∀ n, |(f x).re - (linearRecurrenceDef_118 (q (x, n))).re| ≤ 1 / 2 ^ n := fun n =>
    (abs_re_le_norm (f x - _)).trans (b x n)
  simp only [e]
  refine ⟨fun ⟨n, hn⟩ => by linarith [(abs_le.1 (u n)).1], fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos c) (one_half_lt_one (α := ℝ))
  rw [one_div, inv_pow, ← one_div] at hn
  exact ⟨n, by linarith [(abs_le.1 (u n)).2]⟩

theorem norm_le_lem_856 {x y : ℂ} {c : ℝ} {n : ℕ} (h : ‖x‖ ≤ c) (k : ‖x - y‖ ≤ 1 / 2 ^ n) :
    ‖y‖ ≤ c + 1 := by
  have : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  linarith [norm_le_insert x y]

theorem norm_le_lem_616 {x y x' y' : ℂ} {a b c d : ℝ} (h : ‖x - x'‖ ≤ a) (k : ‖y - y'‖ ≤ b)
    (h' : ‖y‖ ≤ c) (k' : ‖x'‖ ≤ d) : ‖x * y - x' * y'‖ ≤ a * c + d * b := by
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring]
  exact norm_add_le_of_le (norm_mul_le_of_le h h') (norm_mul_le_of_le k' k)

theorem CoreArithmeticNs2664.core_arithmetic_eq_lem_216 (h : CoreArithmeticNs2664 f) (k : ∀ a, f a = g a) : CoreArithmeticNs2664 g := by
  obtain rfl : f = g := funext k
  exact h

theorem CoreArithmeticNs2664.comp (h : CoreArithmeticNs2664 f) {s : B → A} (hs : Computable s) : CoreArithmeticNs2664 fun b => f (s b) := by
  obtain ⟨q, a, b⟩ := h
  exact ⟨fun x => q (s x.1, x.2), by fun_prop, fun x n => b _ _⟩

theorem CoreArithmeticNs2664.int {n : A → ℤ} (h : Computable n) : CoreArithmeticNs2664 fun a => (n a : ℂ) := by
  exact (linear_recurrence_lt_of_computable_lem_2 (t := fun a => ((n a, 0), 0)) (by fun_prop)).core_arithmetic_eq_lem_216 fun a => by simp [linearRecurrenceDef_118]

theorem CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 {n : A → ℕ} (h : Computable n) : CoreArithmeticNs2664 fun a => (n a : ℂ) := by
  exact (CoreArithmeticNs2664.int (LinearRecurrenceNatNs8.natCast h)).core_arithmetic_eq_lem_216 fun a => by simp

theorem CoreArithmeticNs2664.i : CoreArithmeticNs2664 fun _ : A => I := by
  exact (linear_recurrence_lt_of_computable_lem_2 (t := fun _ => ((0, 1), 0)) (by fun_prop)).core_arithmetic_eq_lem_216 fun a => by simp [linearRecurrenceDef_118]

theorem CoreArithmeticNs2664.bound (h : CoreArithmeticNs2664 f) : ∃ b : A → ℕ, Computable b ∧ ∀ a, ‖f a‖ ≤ b a := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine ⟨fun x => computableDef_16 (q (x, 0)) + 1, by fun_prop, fun x => ?_⟩
  have := b x 0
  have := norm_abs_le_lem_142 (q (x, 0))
  have := norm_le_insert' (f x) (linearRecurrenceDef_118 (q (x, 0)))
  push_cast
  norm_num at *
  linarith

theorem CoreArithmeticNs2664.add (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) : CoreArithmeticNs2664 fun a => f a + g a := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  obtain ⟨q', a', b'⟩ := computable_norm_le_lem_2.1 k
  refine linear_recurrence_prop_of_computable_norm_lem (q := fun x => linearRecurrenceDef_136 (q x) (q' x)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  rw [linear_recurrence_eq_lem_584, add_sub_add_comm]
  refine (norm_add_le_of_le (b x n) (b' x n)).trans_eq ?_
  push_cast
  ring

theorem CoreArithmeticNs2664.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs2664 f) : CoreArithmeticNs2664 fun a => -f a := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine computable_norm_le_lem_2.2 ⟨fun x => ((-(q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← norm_neg]
  congr 1
  simp only [linearRecurrenceDef_118]
  push_cast
  ring

theorem CoreArithmeticNs2664.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) : CoreArithmeticNs2664 fun a => f a - g a := by
  exact (h.add k.mvpoly_poly_eq_lem_14).core_arithmetic_eq_lem_216 fun a => (sub_eq_add_neg _ _).symm

theorem CoreArithmeticNs2664.mul (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) : CoreArithmeticNs2664 fun a => f a * g a := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨d, d₁, d₂⟩ := k.bound
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  obtain ⟨q', a', b'⟩ := computable_norm_le_lem_2.1 k
  refine linear_recurrence_prop_of_computable_norm_lem (q := fun x => linearRecurrenceDef_216 (q x) (q' x)) (c := fun x => c x + d x + 1) (by fun_prop)
    (by fun_prop) fun x n => ?_
  have := norm_le_lem_616 (b x n) (b' x n) (d₂ x) ((norm_le_lem_856 (c₂ x) (b x n)))
  rw [linear_recurrence_eq_lem_350]
  refine this.trans_eq ?_
  push_cast
  ring

theorem CoreArithmeticNs2664.conj (h : CoreArithmeticNs2664 f) : CoreArithmeticNs2664 fun a => conj (f a) := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine computable_norm_le_lem_2.2 ⟨fun x => (((q x).1.1, -(q x).1.2), (q x).2), by fun_prop, fun x n => ?_⟩
  refine Eq.trans_le ?_ (b x n)
  rw [← Complex.norm_conj (f x - _)]
  congr 1
  simp [linearRecurrenceDef_118]

theorem CoreArithmeticNs2664.computable_eq_lem_50 {p : A → Prop} [DecidablePred p] (hp : ComputablePred p) (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) :
    CoreArithmeticNs2664 fun a => if p a then f a else g a := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  obtain ⟨q', a', b'⟩ := computable_norm_le_lem_2.1 k
  refine computable_norm_le_lem_2.2 ⟨fun x => if p x.1 then q x else q' x,
    LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_722 hp Computable.fst) a a', fun x n => ?_⟩
  by_cases c : p x
  · simpa only [if_pos c] using b x n
  · simpa only [if_neg c] using b' x n

theorem CoreArithmeticNs2664.core_arithmetic_le_lem_36 (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) : REPred fun a => ‖f a‖ < ‖g a‖ := by
  refine (linear_recurrence_lt_lem_4 ((k.mul k.conj).core_arithmetic_prop_lem_12 (h.mul h.conj))).of_eq fun a => ?_
  rw [mul_conj', mul_conj', ← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_re, sub_pos]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero

theorem CoreArithmeticNs2664.matrix_linear_ne_zero_of_matrix_lem_2 (h : CoreArithmeticNs2664 f) (k : CoreArithmeticNs2664 g) : REPred fun a => f a ≠ g a := by
  exact ((CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 0)).core_arithmetic_le_lem_36 (h.core_arithmetic_prop_lem_12 k)).of_eq fun a => by simp [sub_eq_zero]

theorem CoreArithmeticNs2664.core_arithmetic_eq_lem_90 (h : CoreArithmeticNs2664 f) (k : ∀ a, f a ≠ 0) : CoreArithmeticNs2664 fun a => (f a)⁻¹ := by
  obtain ⟨c, c₁, c₂⟩ := ArtinGaloisNs1542.computable_prop_lem_112 ((CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)).core_arithmetic_le_lem_36
    ((h.comp Computable.fst).mul (CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (A := A × ℕ) Computable.snd))) fun a => by
      obtain ⟨m, hm⟩ := exists_nat_gt ‖f a‖⁻¹
      refine ⟨m, ?_⟩
      rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 (k a))] at hm
      simpa using hm
  obtain ⟨q, q₁, q₂⟩ := ArtinGaloisNs1542.computable_prop_lem_112 (A := A × ℕ) (B := (ℤ × ℤ) × ℕ)
    (((((h.comp (s := fun x : (A × ℕ) × (ℤ × ℤ) × ℕ => x.1.1) (by fun_prop)).mul
      (linear_recurrence_lt_of_computable_lem_2 Computable.snd)).core_arithmetic_prop_lem_12 (CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1))).mul
      (CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (n := fun x => 2 ^ x.1.2) (by fun_prop))).core_arithmetic_le_lem_36 (CoreArithmeticNs2664.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)))
    fun a => by
      have linear_recurrence_eq_lem_96 := norm_pos_iff.2 (k a.1)
      obtain ⟨t, ht⟩ := norm_exists_lem_20 (f a.1)⁻¹ (ε := (‖f a.1‖ * 2 ^ a.2)⁻¹) (by positivity)
      refine ⟨t, ?_⟩
      have e : f a.1 * linearRecurrenceDef_118 t - 1 = -(f a.1 * ((f a.1)⁻¹ - linearRecurrenceDef_118 t)) := by
        rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
      rw [← one_div (_ * _), lt_div_iff₀ (by positivity)] at ht
      simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
        Nat.cast_ofNat, Complex.norm_ofNat]
      linarith
  refine linear_recurrence_prop_of_computable_norm_lem q₁ c₁ fun a n => ?_
  have u := c₂ a
  have v := q₂ (a, n)
  have e : f a * linearRecurrenceDef_118 (q (a, n)) - 1 = -(f a * ((f a)⁻¹ - linearRecurrenceDef_118 (q (a, n)))) := by
    rw [mul_sub, mul_inv_cancel₀ (k _), neg_sub]
  simp only [Nat.cast_one, e, norm_mul, norm_neg, norm_one, Nat.cast_pow, norm_pow,
    Nat.cast_ofNat, Complex.norm_ofNat, Complex.norm_natCast] at u v
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ ‖(f a)⁻¹ - linearRecurrenceDef_118 (q (a, n))‖ * 2 ^ n := by positivity
  have : (0 : ℝ) ≤ c a := by positivity
  nlinarith

theorem CoreArithmeticNs2664.convexMeasureDef_2 {s : A × ℕ → ℂ} (h : CoreArithmeticNs2664 s) (k : ∀ a n, ‖f a - s (a, n)‖ ≤ 1 / 2 ^ n) : CoreArithmeticNs2664 f := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine linear_recurrence_prop_of_computable_norm_lem (q := fun x => q (x, x.2)) (c := fun _ => 2) (by fun_prop) (by fun_prop)
    fun x n => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s (x, n)) _).trans
    ((add_le_add (k x n) (b (x, n) n)).trans_eq ?_)
  push_cast
  ring

theorem CoreArithmeticNs2664.linear_recurrence_eq_of_computable_lem_2 {s : A × B → ℂ} (h : CoreArithmeticNs2664 s) {l : A → List B} (hl : Computable l) :
    CoreArithmeticNs2664 fun a => ((l a).map fun b => s (a, b)).sum := by
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine linear_recurrence_prop_of_computable_norm_lem (q := fun x => (l x.1).foldr (fun y t => linearRecurrenceDef_136 (q ((x.1, y), x.2)) t) ((0, 0), 0))
    (c := fun x => (l x).length) (by fun_prop) (by fun_prop) fun x n => ?_
  dsimp only
  induction l x with
  | nil => simp [linearRecurrenceDef_118]
  | cons y L ih =>
    rw [List.map_cons, List.sum_cons, List.foldr_cons, linear_recurrence_eq_lem_584, add_sub_add_comm]
    refine (norm_add_le_of_le (b _ n) ih).trans_eq ?_
    rw [List.length_cons]
    push_cast
    ring

theorem CoreArithmeticNs2664.linear_recurrence_eq_of_computable_lem_4 {s : A × B → ℂ} (h : CoreArithmeticNs2664 s) {l : A → List B} (hl : Computable l) :
    CoreArithmeticNs2664 fun a => ((l a).map fun b => s (a, b)).prod := by
  obtain ⟨c, c₁, c₂⟩ := h.bound
  obtain ⟨q, a, b⟩ := computable_norm_le_lem_2.1 h
  refine linear_recurrence_prop_of_computable_norm_lem (q := fun x => (l x.1).foldr (fun y t => linearRecurrenceDef_216 (q ((x.1, y), x.2)) t) ((1, 0), 0))
    (c := fun x => (l x).length * (((l x).map fun y => c (x, y)).sum + 1) ^ (l x).length)
    (by fun_prop) (by fun_prop) fun x n => ?_
  have hM : ∀ y ∈ l x, c (x, y) ≤ ((l x).map fun y => c (x, y)).sum := fun y hy =>
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  dsimp only
  generalize ((l x).map fun y => c (x, y)).sum = M at hM
  have MatrixLinearNs328 : (0 : ℝ) ≤ M := by positivity
  suffices ‖((l x).map fun b => s (x, b)).prod‖ ≤ (M + 1) ^ (l x).length ∧ _ from this.2
  generalize l x = L at hM ⊢
  induction L with
  | nil => simp [linearRecurrenceDef_118]
  | cons y L ih =>
    obtain ⟨i₁, i₂⟩ := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    have u : ‖s (x, y)‖ ≤ M := (c₂ _).trans (Nat.cast_le.2 (hM y List.mem_cons_self))
    rw [List.map_cons, List.prod_cons, List.foldr_cons, linear_recurrence_eq_lem_350, List.length_cons, norm_mul]
    have : (0 : ℝ) ≤ (M + 1) ^ L.length := by positivity
    refine ⟨?_, (norm_le_lem_616 (b _ n) i₂ i₁ (norm_le_lem_856 u (b _ n))).trans ?_⟩
    · rw [pow_succ']
      exact mul_le_mul (by linarith) i₁ (norm_nonneg _) (by positivity)
    · rw [← sub_nonneg]
      push_cast
      ring_nf
      positivity

theorem CoreArithmeticNs2664.sum_mem_of_computable_lem {s : A × ℕ → ℂ} (h : CoreArithmeticNs2664 s) {n : A → ℕ} (hn : Computable n) :
    CoreArithmeticNs2664 fun a => ∑ k ∈ Finset.range (n a), s (a, k) := by
  exact (h.linear_recurrence_eq_of_computable_lem_2 (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun a => by
    induction n a with
    | zero => simp
    | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem CoreArithmeticNs2664.pow (h : CoreArithmeticNs2664 f) {n : A → ℕ} (hn : Computable n) : CoreArithmeticNs2664 fun a => f a ^ n a := by
  exact ((h.comp (B := A × ℕ) Computable.fst).linear_recurrence_eq_of_computable_lem_4 (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun a => by simp

end LinearRecurrenceNs142
