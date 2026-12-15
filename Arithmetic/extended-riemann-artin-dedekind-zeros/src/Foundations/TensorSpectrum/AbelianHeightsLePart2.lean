module
public import Foundations.TensorSpectrum.TransPart2
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace TensorSpectrum
open Finset Filter
set_option linter.unusedSectionVars false

lemma abelian_heights_le_lem_300 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : PlacedSiteTensor K V → ℝ}

noncomputable def threeSiteGhzOrWittVar (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  propIndicator (x u = x v ∧ x u = x w)

noncomputable def g (φ : PlacedSiteTensor K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (mkPlacedTensor (threeSiteGhzOrWittVar K Bool u v w))) / Real.log 2
noncomputable def d (φ : PlacedSiteTensor K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem_4 (h : IsMultiplicativeSpectrumPoint φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.core_arithmetic_prop_lem_12 (fun _ => f) fun x => by simp [threeSiteGhzOrWittVar]

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_eq_lem_25564 (h : IsMultiplicativeSpectrumPoint φ) (n u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K (Fin n → X) u v w)) = φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [tensorPower, threeSiteGhzOrWittVar, prod_eq_lem_438, funext_iff, forall_and]

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_lem_1610 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (u v w) : 1 ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) :=
  h.matrix_linear_le_lem_14 _ (fun _ => Classical.arbitrary X) (by simp [threeSiteGhzOrWittVar])

lemma IsMultiplicativeSpectrumPoint.log_le_lem_16 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.core_arithmetic_le_lem_1610 (X := Bool) u v w)) (by positivity)
lemma IsMultiplicativeSpectrumPoint.tensor_liouville_eq_zero_lem_14 (h : IsMultiplicativeSpectrumPoint φ) (u v) : 0 ≤ d φ u v := h.log_le_lem_16 u v v

lemma IsMultiplicativeSpectrumPoint.log_exp_card_eq_lem_12 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : φ (mkPlacedTensor (threeSiteGhzOrWittVar K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.core_arithmetic_le_lem_1610 (X := Bool) u v w])).symm

private lemma core_arithmetic_le_lem_5178 {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  abelian_heights_le_lem_300 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma IsMultiplicativeSpectrumPoint.card_eq_lem_386 (h : IsMultiplicativeSpectrumPoint φ) [Nonempty X] (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.core_arithmetic_le_of_card_lem_4 hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.log_le_lem_16 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.core_arithmetic_eq_lem_25564, h.log_exp_card_eq_lem_12, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (core_arithmetic_le_lem_5178 Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (core_arithmetic_le_lem_5178 Fintype.card_ne_zero (zero_lt_one.trans_le (h.core_arithmetic_le_lem_1610 u v w)) (by positivity)
      q.2 p.1)

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show threeSiteGhzOrWittVar K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.card_eq_lem_386, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.log_le_lem_16 u v w)

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_of_card_lem_8 (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (mkPlacedTensor (threeSiteGhzOrWittVar K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.card_eq_lem_386, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.log_le_lem_16 u v w)

lemma core_arithmetic_prop_lem_3542 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma TensorRestricts.move (u v : V) (G : X → (V → Y) → K) : TensorRestricts (val_iff_lem_392 u G) (tensorKronecker (threeSiteGhzOrWittVar K X u v v) (val_iff_lem_392 v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact TensorRestricts.sub' (fun _ p => (p.1, p)) fun z => by simp [tensorKronecker, val_iff_lem_392, threeSiteGhzOrWittVar]
  · exact (TensorRestricts.core_arithmetic_prop_of_sum_lem_90 v (fun _ _ => 1) (G := fun t z => propIndicator ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [val_iff_lem_392]).trans
      (TensorRestricts.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [val_iff_lem_392, tensorKronecker, threeSiteGhzOrWittVar, Ne.symm huv])

lemma IsMultiplicativeSpectrumPoint.move (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (mkPlacedTensor (val_iff_lem_392 u G)) ≤ 2 ^ (r * d φ u v) * φ (mkPlacedTensor (val_iff_lem_392 v G)) :=
  (h.tensor_liouville_le_lem_2 (TensorRestricts.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.core_arithmetic_le_of_card_lem hr u v v) (h.tensor_liouville_le_lem_6 _)

lemma log_card_ne_zero_lem (u v) : d φ u v = d φ v u := by
  unfold d g threeSiteGhzOrWittVar
  simp only [and_self, eq_comm]

lemma IsMultiplicativeSpectrumPoint.tensor_liouville_eq_zero_lem_36 (h : IsMultiplicativeSpectrumPoint φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.core_arithmetic_prop_lem_12 (fun _ => @id Bool) fun x => by simp [threeSiteGhzOrWittVar]).trans
    (h.log_height_finrank_log_le_lem u fun _ : Bool => (1:K))) (h.core_arithmetic_le_lem_1610 (X := Bool) u u u)]

lemma IsMultiplicativeSpectrumPoint.core_arithmetic_le_lem_1652 (h : IsMultiplicativeSpectrumPoint φ) (u v) : d φ u v ≤ 1 := by
  have := h.log_card_sum_le_lem_2 (G := threeSiteGhzOrWittVar K Bool u v v)
    (fun b x => propIndicator (x u = b) * propIndicator (x v = b))
    (fun x => by simp only [threeSiteGhzOrWittVar, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.tensor_liouville_le_lem_2 (TensorRestricts.core_arithmetic_eq_lem_236 u (fun t => propIndicator (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.log_height_finrank_log_le_lem v fun t : Bool => propIndicator (t = b))
  exact core_arithmetic_prop_lem_3542 ((h.log_exp_card_eq_lem_12 u v v).symm.trans_le (by simpa using this))

lemma IsMultiplicativeSpectrumPoint.det_eq_lem_342 (h : IsMultiplicativeSpectrumPoint φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := propIndicator (s = z w)
  have h2 : φ (mkPlacedTensor (val_iff_lem_392 v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.tensor_liouville_eq_zero_lem_36, Real.rpow_zero]; exact h.log_height_finrank_log_le_lem v fun p : Bool × Bool => propIndicator (p.1 = p.2)
    · exact (h.core_arithmetic_prop_lem_12 (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [threeSiteGhzOrWittVar, val_iff_lem_392, G, Ne.symm hvw]).trans (h.log_exp_card_eq_lem_12 v w w).le
  refine core_arithmetic_prop_lem_3542 ((h.log_exp_card_eq_lem_12 u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.core_arithmetic_prop_lem_12 (fun _ b => (b, b)) fun x => by simp [threeSiteGhzOrWittVar, val_iff_lem_392, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma IsMultiplicativeSpectrumPoint.inj_exists_of_matrix_lem (h : IsMultiplicativeSpectrumPoint φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (mkPlacedTensor fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.tensor_liouville_le_lem_2 (TensorRestricts.sum_eq_lem_600 p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.log_height_finrank_log_le_lem q fun pr : X × Y => b pr.2 pr.1)))

end TensorSpectrum
