module

public import Proofs.Measure.MeasureZmodPrime48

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
  filter_upwards [aux_lem_1510 100, aux_lem_28924 100 2, eventually_lem_13] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace AuxNs6177
variable {s : Sc} (h : AuxNs6177 s)
include h
theorem aux_sym_2130 : 0 < s.t := by linarith [h.t]
theorem aux_le_lem_8375 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem aux_sym_7269 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.aux_le_lem_8375]
theorem aux_sym_95 : 1 ≤ s.lam := by linarith [h.aux_sym_7269]
theorem aux_sym_9855 : 0 < s.lam := by linarith [h.aux_sym_7269]
theorem aux_lt_lem_457 (a : ℕ) : 0 < s.aux_sym_5656 a := pow_pos (inv_pos.2 h.aux_sym_2130) a
theorem aux_lt_lem_822 (c : ℕ) : 0 < s.aux_sym_1530 c := pow_pos (inv_pos.2 h.aux_sym_9855) c
theorem aux_le_lem_9100 {a b : ℕ} (hab : a ≤ b) : s.aux_sym_5656 b ≤ s.aux_sym_5656 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.aux_sym_2130).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem aux_le_lem_7423 {a b : ℕ} (hab : a ≤ b) : s.aux_sym_1530 b ≤ s.aux_sym_1530 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.aux_sym_9855).le (inv_le_one_of_one_le₀ h.aux_sym_95) hab
theorem aux_le_lem_8966 (c : ℕ) : s.aux_sym_1530 c ≤ 1 := h.aux_le_lem_7423 (Nat.zero_le c)
theorem aux_eq_lem_7246 : s.lam * s.aux_sym_1530 1 = 1 := by rw [Sc.aux_sym_1530, pow_one, mul_inv_cancel₀ h.aux_sym_9855.ne']
theorem aux_eq_lem_5516 (r a : ℕ) : s.t ^ r * s.aux_sym_5656 (a + r) = s.aux_sym_5656 a := by
  rw [Sc.aux_sym_5656, Sc.aux_sym_5656, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.aux_sym_2130.ne', one_pow, mul_one]
theorem aux_le_lem_1042 (a : ℕ) : 100 * s.aux_sym_5656 (a + 1) ≤ s.aux_sym_5656 a := by
  rw [← h.aux_eq_lem_5516 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.aux_lt_lem_457 _).le
theorem aux_le_lem_7001 {a b : ℕ} (hab : a < b) : 100 * s.aux_sym_5656 b ≤ s.aux_sym_5656 a :=
  le_trans (mul_le_mul_of_nonneg_left (h.aux_le_lem_9100 hab) (by norm_num)) (h.aux_le_lem_1042 a)
theorem aux_le_lem_10239 {a : ℕ} (ha : 0 < a) : 100 * s.aux_sym_5656 a ≤ 1 := h.aux_le_lem_7001 ha
theorem aux_sym_32 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.aux_sym_95 hab
theorem aux_lem_5955 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.aux_sym_7269 (pow_pos h.aux_sym_9855 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.aux_sym_32 hab
theorem aux_le_lem_73 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.aux_sym_95
theorem aux_le_lem_7807 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.aux_lem_5955 ha, h.aux_lem_5955 hb, h.aux_le_lem_73 m]
theorem aux_le_lem_10110 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.aux_sym_9855]
theorem aux_le_lem_6575 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.aux_sym_95.trans h.J) three_ne_zero
theorem aux_le_lem_6993 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.aux_sym_95]
end AuxNs6177

theorem eventually_log_le_lem_9 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ k ≤ m,
    400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_le_lem_39 n h, aux_lem_1510 (400 * ((m + 1) * ((n + 4) * C₀ + 21))), aux_lem_1510 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.aux_sym_363 n C₀ := by
    have := Real.log_le_self (x := s.aux_sym_363 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.AuxNs4597 at this
    linarith
  have aux_sym_5406 : (1 : ℝ) ≤ s.aux_sym_363 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ ^ (m + 1) :=
    calc ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ * s.aux_sym_363 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.aux_sym_363 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.AuxNs4597 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.AuxNs4597
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem eventually_le_lem_16 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, 1 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [eventually_le_lem_39 n h, aux_lem_1510 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.AuxNs4597, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem aux_exists_lem_466 {C₀ : ℕ} {J ε : ℝ} {α : aux_sym_4191 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : AuxNs6603 ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, AuxNs6603 ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem aux_lem_9040 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : AuxNs2909 (aux_sym_271 q l) :=
  (aux_lem_25377 hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (aux_lem_18682 (Equiv.funUnique Unit _))
theorem of_zmod_lem_42 {q : ℕ} {X : aux_sym_1797 → ZMod q} (h : Loc X) : Loc (aux_sym_1850 X) := h.comp fun x => (x.val : ℤ)
theorem le_of_zmod_lem_42 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : |(aux_sym_1850 X ω : ℝ)| ≤ q := by
  rw [aux_sym_1850, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem of_zmod_lem_130 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V) : AuxNs2909 (aux_sym_76 X V) :=
  (Indep.aux_sym_4519 hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem aux_eq_lem_7773 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem aux_eq_lem_2021 {Γ : Type} (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g (aux_decl_574 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem aux_ne_lem_200 (q : ℕ) (m : aux_sym_247) : ∃ l, m ≠ aux_sym_225 q l :=
  (exists_of_finset_lem_3 q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem aux_lt_lem_1032 {Y : Type*} {St : ℕ → Y → Prop} {aux_sym_8606 : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → aux_sym_8606 y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ aux_sym_8606 y := by
  by_contra none
  have h_step_29159 : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, h_step_25476⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := h_step_29159 M le_rfl
  linarith [hN y]

end aux_sym_4249.aux_sym_1256.AuxNs423
