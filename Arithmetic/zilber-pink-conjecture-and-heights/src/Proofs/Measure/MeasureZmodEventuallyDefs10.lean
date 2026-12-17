module

public import Proofs.Measure.MeasureZmodPrime136

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
open aux_sym_10020

structure AuxNs6177 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem eventually_lem_20 : ∀ᶠ s : Sc in aux_decl_282, AuxNs6177 s := by
  filter_upwards [aux_lem_1510 100, aux_lem_28924 100 2, eventually_le_lem_51 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace AuxNs6177
variable {s : Sc} (h : AuxNs6177 s)
include h
theorem aux_sym_2130 : 0 < s.t := by linarith [h.t]
theorem aux_le_lem_8375 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem aux_sym_7269 : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem aux_sym_95 : 1 ≤ s.lam := by linarith [h.aux_sym_7269]
theorem aux_sym_9855 : 0 < s.lam := by linarith [h.aux_sym_7269]
theorem aux_lt_lem_457 (a : ℕ) : 0 < s.aux_sym_5656 a := pow_pos (inv_pos.2 h.aux_sym_2130) a
theorem aux_lt_lem_822 (c : ℕ) : 0 < s.aux_sym_1530 c := pow_pos (inv_pos.2 h.aux_sym_9855) c
theorem aux_le_lem_9100 {a b : ℕ} (hab : a ≤ b) : s.aux_sym_5656 b ≤ s.aux_sym_5656 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.aux_sym_2130.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem aux_le_lem_7423 {a b : ℕ} (hab : a ≤ b) : s.aux_sym_1530 b ≤ s.aux_sym_1530 a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.aux_sym_9855.le) (inv_le_one_of_one_le₀ h.aux_sym_95) hab
theorem aux_le_lem_8966 (c : ℕ) : s.aux_sym_1530 c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.aux_sym_9855.le) (inv_le_one_of_one_le₀ h.aux_sym_95)
theorem aux_eq_lem_7246 : s.lam * s.aux_sym_1530 1 = 1 := by
  rw [Sc.aux_sym_1530, pow_one, mul_inv_cancel₀ h.aux_sym_9855.ne']
theorem aux_eq_lem_5516 (r a : ℕ) : s.t ^ r * s.aux_sym_5656 (a + r) = s.aux_sym_5656 a := by
  rw [Sc.aux_sym_5656, Sc.aux_sym_5656, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.aux_sym_2130.ne', one_pow,
    mul_one]
theorem aux_le_lem_1042 (a : ℕ) : 100 * s.aux_sym_5656 (a + 1) ≤ s.aux_sym_5656 a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.aux_sym_2130]; exact h.t
  rw [Sc.aux_sym_5656, Sc.aux_sym_5656, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.aux_sym_2130) a]
theorem aux_le_lem_7001 {a b : ℕ} (hab : a < b) : 100 * s.aux_sym_5656 b ≤ s.aux_sym_5656 a :=
  (mul_le_mul_of_nonneg_left (h.aux_le_lem_9100 hab) (by norm_num)).trans (h.aux_le_lem_1042 a)
theorem aux_le_lem_10239 {a : ℕ} (ha : 0 < a) : 100 * s.aux_sym_5656 a ≤ 1 := by
  simpa [Sc.aux_sym_5656] using h.aux_le_lem_7001 ha
theorem aux_sym_32 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.aux_sym_95 hab
theorem aux_lem_5955 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.aux_sym_32 hab; rw [pow_succ'] at this; nlinarith [h.aux_sym_7269, pow_pos h.aux_sym_9855 a]
theorem aux_le_lem_73 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.aux_sym_95
theorem aux_le_lem_7807 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.aux_lem_5955 ha, h.aux_lem_5955 hb, pow_pos h.aux_sym_9855 m]
theorem aux_le_lem_10110 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.aux_sym_9855]
theorem aux_le_lem_6575 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.aux_sym_95.trans h.J) (by norm_num)
theorem aux_le_lem_6993 : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.aux_sym_95.trans h.J) two_ne_zero, sq_nonneg s.J]

end AuxNs6177

theorem eventually_le_lem_16 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, 1 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [eventually_le_lem_14 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem eventually_log_le_lem_9 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ k ≤ m,
    400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_le_lem_39 n h, eventually_le_lem_16 n h, aux_lem_1510 (800 + 400 * m * ((n + 4) * C₀ + 21)), aux_lem_1510 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := by exact_mod_cast hb
  have aux_sym_2965 : ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.aux_sym_363 n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) aux_sym_2965
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.AuxNs4597] at hm
  nlinarith

theorem aux_exists_lem_466 {C₀ : ℕ} {J ε : ℝ} {α : aux_sym_4191 C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : AuxNs6603 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, AuxNs6603 ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem aux_lem_9040 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : AuxNs2909 (aux_sym_271 q l) :=
  aux_sym_1069.of_finset_card_lem_16 (aux_lem_19882 hq l)
    ((aux_sym_1069.card_eq_lem_80 hq l).trans (ZMod.card q).symm)
theorem of_zmod_lem_42 {q : ℕ} {X : aux_sym_1797 → ZMod q} (h : Loc X) : Loc (aux_sym_1850 X) := h.comp fun x => (x.val : ℤ)
theorem le_of_zmod_lem_42 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : |(aux_sym_1850 X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem of_zmod_lem_130 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X)
    (hi : Indep X V) : AuxNs2909 (aux_sym_76 X V) :=
  (hi.aux_sym_4519 hX fun v => Equiv.addRight (v : ZMod q)).1
theorem aux_eq_lem_7773 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  rw [← aux_sym_1069.aux_eq_lem_8772, inv_mul_cancel]; rfl
theorem aux_eq_lem_2021 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z := by
  rw [← aux_sym_1069.aux_eq_lem_8772, mul_inv_cancel]; rfl
theorem aux_ne_lem_200 (q : ℕ) (m : aux_sym_247) : ∃ l, m ≠ aux_sym_225 q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem aux_lt_lem_1032 {Y : Type*} {St : ℕ → Y → Prop} {aux_sym_8606 : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → aux_sym_8606 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ aux_sym_8606 y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, h_step_41241⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end aux_sym_4249.aux_sym_1256.AuxNs423
