module
public import Foundations.Finset.FinsetCardSum4
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace aux_sym_6343
open Finset Filter
set_option linter.unusedSectionVars false

lemma aux_le_lem_2390 {x y C : ℝ} (e : ℕ) (hy : 0 < y)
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
  [Fintype Z] [Inhabited V] {φ : aux_decl_822 K V → ℝ}

noncomputable def aux_sym_3790 (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  aux_sym_294 (x u = x v ∧ x u = x w)

noncomputable def g (φ : aux_decl_822 K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (aux_sym_5630 (aux_sym_3790 K Bool u v w))) / Real.log 2
noncomputable def d (φ : aux_decl_822 K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma aux_sym_5458.aux_sym_1500 (h : aux_sym_5458 φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ≤ φ (aux_sym_5630 (aux_sym_3790 K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.aux_sym_60 (fun _ => f) fun x => by simp [aux_sym_3790]

lemma aux_sym_5458.tripleEqualityIndicator_value_fin_fun (h : aux_sym_5458 φ) (n u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K (Fin n → X) u v w)) = φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [aux_sym_9569, aux_sym_3790, prod_eq_lem_128, funext_iff, forall_and]

lemma aux_sym_5458.one_le_tripleEqualityIndicator_value (h : aux_sym_5458 φ) [Nonempty X] (u v w) : 1 ≤ φ (aux_sym_5630 (aux_sym_3790 K X u v w)) :=
  h.aux_sym_95 _ (fun _ => Classical.arbitrary X) (by simp [aux_sym_3790])

lemma aux_sym_5458.aux_sym_342 (h : aux_sym_5458 φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.one_le_tripleEqualityIndicator_value (X := Bool) u v w)) (by positivity)
lemma aux_sym_5458.aux_sym_1976 (h : aux_sym_5458 φ) (u v) : 0 ≤ d φ u v := h.aux_sym_342 u v v

lemma aux_sym_5458.tripleEqualityIndicator_value_bool (h : aux_sym_5458 φ) (u v w) : φ (aux_sym_5630 (aux_sym_3790 K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.one_le_tripleEqualityIndicator_value (X := Bool) u v w])).symm

private lemma aux_le_lem_8045 {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  aux_le_lem_2390 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma aux_sym_5458.aux_eq_lem_9305 (h : aux_sym_5458 φ) [Nonempty X] (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.aux_sym_1500 hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.aux_sym_342 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.tripleEqualityIndicator_value_fin_fun, h.tripleEqualityIndicator_value_bool, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (aux_le_lem_8045 Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (aux_le_lem_8045 Fintype.card_ne_zero (zero_lt_one.trans_le (h.one_le_tripleEqualityIndicator_value u v w)) (by positivity)
      q.2 p.1)

lemma aux_sym_5458.tripleEqualityIndicator_value_le_of_card_le_two_rpow (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (aux_sym_5630 (aux_sym_3790 K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show aux_sym_3790 K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.aux_eq_lem_9305, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.aux_sym_342 u v w)

lemma aux_sym_5458.le_tripleEqualityIndicator_value_of_two_rpow_le_card (h : aux_sym_5458 φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (aux_sym_5630 (aux_sym_3790 K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.aux_eq_lem_9305, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.aux_sym_342 u v w)

lemma aux_lem_30150 {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma AuxNs451.move (u v : V) (G : X → (V → Y) → K) : AuxNs451 (aux_sym_8914 u G) (aux_sym_6806 (aux_sym_3790 K X u v v) (aux_sym_8914 v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact AuxNs451.sub' (fun _ p => (p.1, p)) fun z => by simp [aux_sym_6806, aux_sym_8914, aux_sym_3790]
  · exact (AuxNs451.of_sum_lem_31 v (fun _ _ => 1) (G := fun t z => aux_sym_294 ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [aux_sym_8914]).trans
      (AuxNs451.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [aux_sym_8914, aux_sym_6806, aux_sym_3790, Ne.symm huv])

lemma aux_sym_5458.move (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (aux_sym_5630 (aux_sym_8914 u G)) ≤ 2 ^ (r * d φ u v) * φ (aux_sym_5630 (aux_sym_8914 v G)) :=
  (h.aux_sym_81 (AuxNs451.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.tripleEqualityIndicator_value_le_of_card_le_two_rpow hr u v v) (h.aux_sym_189 _)

lemma aux_sym_336 (u v) : d φ u v = d φ v u := by
  unfold d g aux_sym_3790
  simp only [and_self, eq_comm]

lemma aux_sym_5458.aux_sym_5506 (h : aux_sym_5458 φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.aux_sym_60 (fun _ => @id Bool) fun x => by simp [aux_sym_3790]).trans
    (h.aux_lem_1651 u fun _ : Bool => (1:K))) (h.one_le_tripleEqualityIndicator_value (X := Bool) u u u)]

lemma aux_sym_5458.d_le_one (h : aux_sym_5458 φ) (u v) : d φ u v ≤ 1 := by
  have := h.aux_lem_504 (G := aux_sym_3790 K Bool u v v)
    (fun b x => aux_sym_294 (x u = b) * aux_sym_294 (x v = b))
    (fun x => by simp only [aux_sym_3790, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.aux_sym_81 (AuxNs451.aux_decl_367 u (fun t => aux_sym_294 (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.aux_lem_1651 v fun t : Bool => aux_sym_294 (t = b))
  exact aux_lem_30150 ((h.tripleEqualityIndicator_value_bool u v v).symm.trans_le (by simpa using this))

lemma aux_sym_5458.aux_sym_9805 (h : aux_sym_5458 φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := aux_sym_294 (s = z w)
  have h2 : φ (aux_sym_5630 (aux_sym_8914 v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.aux_sym_5506, Real.rpow_zero]; exact h.aux_lem_1651 v fun p : Bool × Bool => aux_sym_294 (p.1 = p.2)
    · exact (h.aux_sym_60 (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [aux_sym_3790, aux_sym_8914, G, Ne.symm hvw]).trans (h.tripleEqualityIndicator_value_bool v w w).le
  refine aux_lem_30150 ((h.tripleEqualityIndicator_value_bool u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.aux_sym_60 (fun _ b => (b, b)) fun x => by simp [aux_sym_3790, aux_sym_8914, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma aux_sym_5458.aux_decl_128 (h : aux_sym_5458 φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (aux_sym_5630 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.aux_sym_81 (AuxNs451.sum_lem_62 p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.aux_lem_1651 q fun pr : X × Y => b pr.2 pr.1)))

end aux_sym_6343
