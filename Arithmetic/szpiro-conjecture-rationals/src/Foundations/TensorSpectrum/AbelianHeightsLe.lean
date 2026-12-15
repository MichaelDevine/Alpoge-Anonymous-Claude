module
public import Foundations.TensorSpectrum.Trans
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace TensorSpectrum
open Finset Filter
set_option linter.unusedSectionVars false

lemma abelian_heights_le_lem_300 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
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
  [Inhabited V] {φ : PlacedSiteTensor K V → ℝ}

noncomputable def threeSiteGhzOrWittVar (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  propIndicator (x u = x v ∧ x u = x w)

noncomputable def g (φ : PlacedSiteTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (mkPlacedTensor (threeSiteGhzOrWittVar K Bool u v w))) / Real.log 2
noncomputable def d (φ : PlacedSiteTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem_4 (h : IsMultiplicativeSpectrumPoint φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ => e) fun x => by simp [threeSiteGhzOrWittVar])

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_25564 (h : IsMultiplicativeSpectrumPoint φ) (n u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K (Fin n → X) u v w)) = φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [threeSiteGhzOrWittVar, tensorPower, prod_eq_lem_438, funext_iff, forall_and]

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_lem_1610 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (u v w) : 1 ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) :=
  h.matrix_linear_le_lem_14 _ (fun _ => Classical.arbitrary X) (by simp [threeSiteGhzOrWittVar])

lemma IsMultiplicativeSpectrumPoint.log_le_lem_16 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.core_arithmetic_le_lem_1610 u v w)) (Real.log_nonneg one_le_two)
lemma IsMultiplicativeSpectrumPoint.tensor_liouville_eq_zero_lem_14 (h : IsMultiplicativeSpectrumPoint φ) (u v) : 0 ≤ d φ u v := h.log_le_lem_16 ..

lemma IsMultiplicativeSpectrumPoint.log_exp_card_eq_lem_12 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : φ (mkPlacedTensor (threeSiteGhzOrWittVar K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.core_arithmetic_le_lem_1610 u v w))]

lemma IsMultiplicativeSpectrumPoint.card_eq_lem_386 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.log_le_lem_16 u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (abelian_heights_le_lem_300 (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (abelian_heights_le_lem_300 (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.core_arithmetic_le_lem_1610 u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.core_arithmetic_eq_lem_25564, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.core_arithmetic_le_of_card_lem_4 (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.core_arithmetic_eq_lem_25564, h.log_exp_card_eq_lem_12, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.core_arithmetic_le_of_card_lem_4 (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.core_arithmetic_eq_lem_25564, h.log_exp_card_eq_lem_12, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (threeSiteGhzOrWittVar K X u v w) 0, h.zero]; positivity
  · rw [h.card_eq_lem_386, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.log_le_lem_16 ..)

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem_8 (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.card_eq_lem_386, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.log_le_lem_16 ..)

lemma core_arithmetic_prop_lem_3542 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma TensorRestricts.move (u v : V) (G : X → (V → Y) → K) : TensorRestricts (val_iff_lem_392 u G) (tensorKronecker (threeSiteGhzOrWittVar K X u v v) (val_iff_lem_392 v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact TensorRestricts.sub' (fun _ s => (s.1, s)) fun x => by simp [tensorKronecker, threeSiteGhzOrWittVar]
  · refine TensorRestricts.trans (T := val_iff_lem_392 v fun (t : X) (z : V → X × Y) =>
      propIndicator ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact TensorRestricts.core_arithmetic_prop_of_sum_lem_90 v (fun _ _ => (1:K)) fun z => by simp [val_iff_lem_392]
    · exact TensorRestricts.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [tensorKronecker, threeSiteGhzOrWittVar, val_iff_lem_392, huv]

lemma IsMultiplicativeSpectrumPoint.move (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (mkPlacedTensor (val_iff_lem_392 u G)) ≤ 2 ^ (r * d φ u v) * φ (mkPlacedTensor (val_iff_lem_392 v G)) := by
  refine (h.tensor_liouville_le_lem_2 (TensorRestricts.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.core_arithmetic_le_of_card_lem hr ..) (h.tensor_liouville_le_lem_6 _)

lemma log_card_ne_zero_lem (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [threeSiteGhzOrWittVar]; congr 1; grind

lemma IsMultiplicativeSpectrumPoint.tensor_liouville_eq_zero_lem_36 (h : IsMultiplicativeSpectrumPoint φ) (u) : d φ u u = 0 := by
  refine le_antisymm (core_arithmetic_prop_lem_3542 ?_) (h.tensor_liouville_eq_zero_lem_14 ..)
  rw [d, ← h.log_exp_card_eq_lem_12, Real.rpow_zero]
  convert h.log_height_finrank_log_le_lem u fun _ : Bool => (1:K) using 3; ext; simp [threeSiteGhzOrWittVar]

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_lem_1652 (h : IsMultiplicativeSpectrumPoint φ) (u v) : d φ u v ≤ 1 := by
  refine core_arithmetic_prop_lem_3542 ?_
  rw [d, ← h.log_exp_card_eq_lem_12, Real.rpow_one]
  refine (h.log_card_sum_le_lem_2 (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [threeSiteGhzOrWittVar]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.log_height_finrank_log_le_lem v fun s => if s = b then 1 else 0)
    exact h.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_eq_lem_236 u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma IsMultiplicativeSpectrumPoint.det_eq_lem_342 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine core_arithmetic_prop_lem_3542 ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => propIndicator (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.log_exp_card_eq_lem_12 u w, ← h.log_exp_card_eq_lem_12 v w]
  refine (h.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ s => (s, s)) fun x => by simp [threeSiteGhzOrWittVar, val_iff_lem_392])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases core_arithmetic_eq_lem_15176 : v = w
  · subst core_arithmetic_eq_lem_15176
    exact (h.log_height_finrank_log_le_lem v fun s : Bool × Bool => propIndicator (s.1 = s.2)).trans (h.core_arithmetic_le_lem_1610 ..)
  · exact h.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [threeSiteGhzOrWittVar, val_iff_lem_392, core_arithmetic_eq_lem_15176])

lemma IsMultiplicativeSpectrumPoint.inj_exists_of_matrix_lem (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (mkPlacedTensor fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.tensor_liouville_le_lem_2 (TensorRestricts.sum_eq_lem_600 p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.log_height_finrank_log_le_lem q fun s : X × Y => b s.2 s.1)

end TensorSpectrum
