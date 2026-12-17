module
public import Foundations.Finset.FinsetCardIInter
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace aux_sym_6343
open Finset Filter
set_option linter.unusedSectionVars false

lemma aux_le_lem_2390 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : aux_decl_822 K V → ℝ}

noncomputable def aux_sym_3790 (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  aux_sym_294 (x u = x v ∧ x u = x w)

noncomputable def g (φ : aux_decl_822 K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (aux_sym_5630 (aux_sym_3790 K Bool u v w))) / Real.log 2
noncomputable def d (φ : aux_decl_822 K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma aux_sym_5458.aux_sym_1500 (h : aux_sym_5458 φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ≤ φ (aux_sym_5630 (aux_sym_3790 K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.aux_sym_81 (AuxNs451.sub' (fun _ => e) fun x => by simp [aux_sym_3790])

lemma aux_sym_5458.tripleEqualityIndicator_value_fin_fun (h : aux_sym_5458 φ) (n u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K (Fin n → X) u v w)) = φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [aux_sym_3790, aux_sym_9569, prod_eq_lem_128, funext_iff, forall_and]

lemma aux_sym_5458.one_le_tripleEqualityIndicator_value (h : aux_sym_5458 φ) [Nonempty X] (u v w) : 1 ≤ φ (aux_sym_5630 (aux_sym_3790 K X u v w)) :=
  h.aux_sym_95 _ (fun _ => Classical.arbitrary X) (by simp [aux_sym_3790])

lemma aux_sym_5458.aux_sym_342 (h : aux_sym_5458 φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_tripleEqualityIndicator_value u v w)) (Real.log_nonneg one_le_two)
lemma aux_sym_5458.aux_sym_1976 (h : aux_sym_5458 φ) (u v) : 0 ≤ d φ u v := h.aux_sym_342 ..

lemma aux_sym_5458.tripleEqualityIndicator_value_bool (h : aux_sym_5458 φ) (u v w) : φ (aux_sym_5630 (aux_sym_3790 K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.one_le_tripleEqualityIndicator_value u v w))]

lemma aux_sym_5458.aux_eq_lem_9305 (h : aux_sym_5458 φ) [Nonempty X] (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.aux_sym_342 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (aux_le_lem_2390 (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (aux_le_lem_2390 (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.one_le_tripleEqualityIndicator_value u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.tripleEqualityIndicator_value_fin_fun, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.aux_sym_1500 (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.tripleEqualityIndicator_value_fin_fun, h.tripleEqualityIndicator_value_bool, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.aux_sym_1500 (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.tripleEqualityIndicator_value_fin_fun, h.tripleEqualityIndicator_value_bool, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma aux_sym_5458.tripleEqualityIndicator_value_le_of_card_le_two_rpow (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (aux_sym_3790 K X u v w) 0, h.zero]; positivity
  · rw [h.aux_eq_lem_9305, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.aux_sym_342 ..)

lemma aux_sym_5458.le_tripleEqualityIndicator_value_of_two_rpow_le_card (h : aux_sym_5458 φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (aux_sym_5630 (aux_sym_3790 K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.aux_eq_lem_9305, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.aux_sym_342 ..)

lemma aux_lem_30150 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma AuxNs451.move (u v : V) (G : X → (V → Y) → K) : AuxNs451 (aux_sym_8914 u G) (aux_sym_6806 (aux_sym_3790 K X u v v) (aux_sym_8914 v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact AuxNs451.sub' (fun _ s => (s.1, s)) fun x => by simp [aux_sym_6806, aux_sym_3790]
  · refine AuxNs451.trans (T := aux_sym_8914 v fun (t : X) (z : V → X × Y) =>
      aux_sym_294 ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact AuxNs451.of_sum_lem_31 v (fun _ _ => (1:K)) fun z => by simp [aux_sym_8914]
    · exact AuxNs451.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [aux_sym_6806, aux_sym_3790, aux_sym_8914, huv]

lemma aux_sym_5458.move (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (aux_sym_5630 (aux_sym_8914 u G)) ≤ 2 ^ (r * d φ u v) * φ (aux_sym_5630 (aux_sym_8914 v G)) := by
  refine (h.aux_sym_81 (AuxNs451.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.tripleEqualityIndicator_value_le_of_card_le_two_rpow hr ..) (h.aux_sym_189 _)

lemma aux_sym_336 (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [aux_sym_3790]; congr 1; grind

lemma aux_sym_5458.aux_sym_5506 (h : aux_sym_5458 φ) (u) : d φ u u = 0 := by
  refine le_antisymm (aux_lem_30150 ?_) (h.aux_sym_1976 ..)
  rw [d, ← h.tripleEqualityIndicator_value_bool, Real.rpow_zero]
  convert h.aux_lem_1651 u fun _ : Bool => (1:K) using 3; ext; simp [aux_sym_3790]

lemma aux_sym_5458.d_le_one (h : aux_sym_5458 φ) (u v) : d φ u v ≤ 1 := by
  refine aux_lem_30150 ?_
  rw [d, ← h.tripleEqualityIndicator_value_bool, Real.rpow_one]
  refine (h.aux_lem_504 (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [aux_sym_3790]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.aux_lem_1651 v fun s => if s = b then 1 else 0)
    exact h.aux_sym_81 (AuxNs451.aux_decl_367 u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma aux_sym_5458.aux_sym_9805 (h : aux_sym_5458 φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine aux_lem_30150 ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => aux_sym_294 (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.tripleEqualityIndicator_value_bool u w, ← h.tripleEqualityIndicator_value_bool v w]
  refine (h.aux_sym_81 (AuxNs451.sub' (fun _ s => (s, s)) fun x => by simp [aux_sym_3790, aux_sym_8914])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases aux_sym_6589 : v = w
  · subst aux_sym_6589
    exact (h.aux_lem_1651 v fun s : Bool × Bool => aux_sym_294 (s.1 = s.2)).trans (h.one_le_tripleEqualityIndicator_value ..)
  · exact h.aux_sym_81 (AuxNs451.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [aux_sym_3790, aux_sym_8914, aux_sym_6589])

lemma aux_sym_5458.aux_decl_128 (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (aux_sym_5630 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.aux_sym_81 (AuxNs451.sum_lem_62 p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.aux_lem_1651 q fun s : X × Y => b s.2 s.1)

end aux_sym_6343
