import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.WittSubspace.SharpFormContradictionPlaquetteAnd

namespace Arithmetic2.CoreArithmeticNs258
open AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm

theorem abs_le_lem_322 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem combinatorics_graph_le_lem_2290 {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem combinatorics_graph_le_lem_828 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact abs_le_lem_322 m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := combinatorics_graph_le_lem_2290 (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem abs_le_lem_224 {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact combinatorics_graph_le_lem_828 (by omega) ih b

theorem abs_le_lem_2360 (h y : ℕ) : tower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (abs_le_lem_322 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', tower]
    have h₁ := combinatorics_graph_le_lem_2290 le_rfl (tower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (tower h y)
    omega

theorem core_arithmetic_le_lem_5722 (h : ℕ) : Monotone (tower h) := fun x y hxy => by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem core_arithmetic_le_lem_5170 (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem core_arithmetic_eq_lem_25590 {h c : ℕ} (hh : 0 < h) (hc : 4 ≤ c) : CoreArithmeticNs3170 fun g => tower h (c * (g + 1) ^ 3) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  refine ⟨fun a b hab => core_arithmetic_le_lem_5722 _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)), fun b => ?_⟩
  have h₁ : (b + 2) * (b + 2) ≤ c * (b + 1) ^ 3 :=
    le_trans (by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]) (Nat.mul_le_mul_right _ hc)
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) * (b + 2)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ tower h (c * (b + 1) ^ 3) := Nat.pow_le_pow_right two_pos (h₁.trans (core_arithmetic_le_lem_5170 _ _))

theorem core_arithmetic_le_of_mono_lem_12 {A : ℕ → ℕ} (mono : Monotone A) (exp : ∀ x, 8 * 2 ^ x ≤ A x + 3) {h c : ℕ}
    (hA : ∀ y, tower h y ≤ A (h + y)) (hh : h ≤ 5) (hc : c ≤ 2 ^ 27) (g : ℕ) :
    tower h (c * (g + 1) ^ 3) ≤ A^[5] g := by
  have lin : ∀ x, 8 * x + 5 ≤ A x := fun x => by
    have := exp x
    have : x < 2 ^ x := Nat.lt_two_pow_self
    omega
  have h₁ : c * (g + 1) ^ 3 ≤ 2 ^ (27 + (g + 1) * 3) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
  have h₂ : 27 + (g + 1) * 3 ≤ A (A g) := by
    have := lin g
    have := lin (A g)
    omega
  have h₃ := Nat.pow_le_pow_right two_pos h₂
  have h₄ := exp (A (A g))
  have h₅ := lin (A (A (A g)))
  have h₆ := Nat.two_pow_pos (A (A g))
  refine (hA _).trans (mono ?_)
  change _ ≤ A (A (A (A g)))
  omega

theorem core_arithmetic_le_lem_6798 : CoreArithmeticNs3170 wittSubspaceDef_714 := by
  unfold wittSubspaceDef_714
  exact core_arithmetic_eq_lem_25590 (by norm_num) (by norm_num)

theorem core_arithmetic_le_lem_6160 (g : ℕ) : wittSubspaceDef_714 g ≤ (ack 4)^[5] g := by
  unfold wittSubspaceDef_714
  exact core_arithmetic_le_of_mono_lem_12 (ack_mono_right 4) (combinatorics_graph_le_lem_2290 (by norm_num)) (abs_le_lem_2360 5) le_rfl (by norm_num) g

theorem core_arithmetic_eq_lem_14258 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (small : ∀ b, G b ≤ (ack 4)^[5] b) (k i : ℕ) {m : ℕ} (hm : m = 4 + (k + i) + 1) :
    CoreArithmeticNs78 k (jump^[i] G) fun g => ack m (g + 5) := by
  subst hm
  refine ⟨h.abs_le_lem_2052 i, fun b => ?_⟩
  rw [← Function.iterate_add_apply]
  exact ((abs_le_lem_224 small (k + i) b).trans (abs_le_lem_322 _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

end Arithmetic2.CoreArithmeticNs258
