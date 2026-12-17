module

public import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
open aux_sym_10020

structure aux_sym_25 (s : Sc) (n C₀ p : ℕ) : Prop where
  aux_sym_1946 : 10 ≤ s.J
  fld_360 : 2 ≤ s.t
  aux_sym_9024 : (n : ℝ) + 1 ≤ s.t
  aux_sym_6560 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  aux_sym_420 : 16 * s.lam ^ 2 * aux_sym_10288 s ≤ 1
  log_fld_35 : ∀ k ≤ 2 * n + 51, Real.log (s.aux_decl_53 n C₀ k) ≤ s.J
  log_fld_18 : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.aux_decl_53 n C₀ k : ℝ) * s.J ^ 5 ≤ s.aux_decl_53 n C₀ (k + 1)
  aux_sym_3613 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.aux_decl_53 n C₀ (k + 1)
  fld_898 : 1 ≤ p

theorem aux_lem_10138 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, s.lam ^ c * aux_sym_10288 s ≤ s.aux_sym_1530 c :=
  (eventually_le_lem_22 c).and (eventually_le_lem_14 0) |>.mono fun _ h =>
    h.1 _ _ (pow_nonneg (inv_nonneg.2 h.2) 3) le_rfl le_rfl

theorem eventually_lem_21 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, aux_sym_25 s n C₀ p.1 := by
  set M : ℝ := (n + 4) * C₀ + 21
  filter_upwards [eventually_le_lem_14 10, eventually_lem_7 4, aux_lem_1510 4, aux_lem_1510 (n + 1), aux_lem_1510 (n * (C₀ + 1)),
    aux_lem_28924 (1 + (2 * n + 51) * M) 1, aux_lem_10138 2, eventually_le_lem_39 n (by omega : 1 ≤ C₀)]
    with s aux_sym_5952 hA h4 ht ht' hl hk ⟨hD1, aux_sym_8433, aux_sym_5308⟩ p
  obtain ⟨-, aux_sym_3877, h_step_17263⟩ := hA
  set B : ℝ := (s.aux_sym_363 n C₀ : ℝ)
  have hJ1 : 1 ≤ s.J := by linarith
  have hJC : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJ1
  have hB : 6 * s.J ^ 5 ≤ B := le_trans (calc
    6 * s.J ^ 5 ≤ s.J ^ 15 * s.J ^ 5 := by
        gcongr; linarith [le_self_pow₀ hJ1 (by norm_num : 15 ≠ 0)]
    _ = 1 * s.J ^ 20 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ (by linarith)) aux_sym_5308
  have hB1 : 1 ≤ B := by nlinarith [one_le_pow₀ (n := 5) hJ1]
  have aux_sym_2965 : ∀ k, (s.aux_decl_53 n C₀ k : ℝ) = B ^ k + 2 := fun k => by simp [Sc.aux_decl_53, B]
  have aux_sym_799 : 1 ≤ s.t := by linarith
  have htl' : s.t ≤ s.lam := le_trans (le_self_pow₀ aux_sym_799 (by norm_num)) aux_sym_3877
  refine ⟨by linarith, by linarith, by linarith, htl', ?_, ?_, fun k hk' => ?_, ?_, fun k => ?_,
    fun k => ?_, p.1.2.one_lt.le⟩
  · nlinarith [le_self_pow₀ (by linarith : 1 ≤ s.lam) (by norm_num : 4 ≠ 0),
      le_self_pow₀ aux_sym_799 (by norm_num : 4 ≠ 0)]
  · have := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by norm_num) (by linarith) :
      s.lam⁻¹ ≤ 4⁻¹) 2
    unfold Sc.aux_sym_1530 at hk; nlinarith
  · have hD0 : 0 ≤ s.AuxNs4597 n C₀ := by linarith
    have : s.lam ≤ s.J := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_17263
    rw [pow_one] at hl
    calc Real.log (s.aux_decl_53 n C₀ k) ≤ Real.log (3 * B ^ k) :=
          Real.log_le_log (by rw [aux_sym_2965]; positivity)
            (by rw [aux_sym_2965]; linarith [one_le_pow₀ (n := k) hB1])
      _ = Real.log 3 + k * s.AuxNs4597 n C₀ := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; rfl
      _ ≤ s.t + (2 * n + 51) * (M * s.t) := by
          gcongr
          · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
          · exact_mod_cast hk'
      _ ≤ s.J := by linarith
  · have aux_sym_2101 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
      calc Real.log (p.1 : ℕ) ≤ Real.log (2 * s.J ^ C₀) :=
          Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
        _ = Real.log 2 + C₀ * s.t := by
            rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; rfl
        _ ≤ _ := by linarith [Real.log_two_lt_d9]
    rw [Nat.cast_pow, Real.log_pow]; have : (n : ℝ) * (C₀ + 1) ≤ s.t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_2101 (Nat.cast_nonneg n)]
  · rw [aux_sym_2965, aux_sym_2965, pow_succ B]
    have hx : 1 ≤ B ^ k := one_le_pow₀ hB1
    nlinarith [mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ B ^ k),
      mul_le_mul_of_nonneg_left hx (pow_pos (by linarith : 0 < s.J) 5).le]
  · calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5
          ≤ (2 * s.J ^ C₀) ^ 2 * (2 * s.J ^ C₀) ^ (n + 1) * s.J ^ 20 := by
          gcongr
          · nlinarith
          · exact p.2.2
          · norm_num
      _ = (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ B ^ (k + 1) + 2 := by linarith [le_self_pow₀ hB1 (by omega : k + 1 ≠ 0)]
      _ = _ := (aux_sym_2965 _).symm

namespace aux_sym_25
variable {s : Sc} {n C₀ p : ℕ} (h : aux_sym_25 s n C₀ p)
include h
theorem aux_le_lem_2037 : 2 ≤ s.J := by linarith [h.aux_sym_1946]
theorem aux_sym_9855 : 0 < s.lam := by linarith [h.fld_360, h.aux_sym_6560]
theorem aux_eq_lem_372 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ h.aux_sym_9855.le
theorem aux_lem_23256 : 0 ≤ s.aux_sym_36 ∧ s.aux_sym_36 ≤ 1 := by
  have ht : 1 ≤ Real.log s.J := le_trans one_le_two h.fld_360
  have : 0 ≤ (Real.log s.J)⁻¹ := inv_nonneg.2 (by linarith)
  exact ⟨pow_nonneg this 2, pow_le_one₀ this (inv_le_one_of_one_le₀ ht)⟩
theorem aux_le_lem_9615 : s.lam ≤ aux_sym_11024 s.aux_sym_36 s.lam ∧ (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨e0, e1⟩ := h.aux_lem_23256
  have hl := h.aux_sym_9855
  rw [aux_sym_11024, aux_sym_231, Real.coe_toNNReal _ (mul_nonneg hl.le (by linarith))]; constructor <;> nlinarith
theorem aux_sym_5122 : aux_sym_197 s.aux_sym_36 ≤ 1 := by
  obtain ⟨e0, e1⟩ := h.aux_lem_23256
  have hq : 0 < 1 - s.aux_sym_36 / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hq)).trans ?_
  rw [div_sub_one hq.ne', div_le_one hq]; linarith
theorem aux_le_lem_9556 (r : ℕ) : 1 ≤ s.aux_sym_7793 r ∧ (s.aux_sym_7793 r : ℝ) = s.t ^ r := by
  have h1 : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.fld_360])
  have h2 : (s.aux_sym_7793 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (by linarith)
  exact ⟨by rw [← NNReal.coe_le_coe, h2, NNReal.coe_one]; exact h1, h2⟩
theorem aux_le_lem_2674 {ϱ : ℝ} (h_step_2350 : ϱ ≤ 2 * s.lam) : 4 * ϱ * aux_sym_10288 s ≤ 1 := by
  have hk := aux_le_lem_2907 s
  nlinarith [h.aux_sym_420, mul_nonneg (sub_nonneg.2 h_step_2350) hk,
    mul_nonneg (mul_nonneg h.aux_sym_9855.le hk) (by linarith [h.fld_360, h.aux_sym_6560] : 0 ≤ 2 * s.lam - 1)]
theorem zmod_log_le_lem_15 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_fld_18.trans h.sq_le
theorem zmod_log_le_lem_5 {k : ℕ} (hk : k ≤ 2 * n + 51) :
    Real.log (Fintype.card (ZMod (s.aux_decl_53 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]; exact h.log_fld_35 k hk
theorem aux_le_lem_62 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J ^ 5 := by have := h.aux_le_lem_2037; positivity
  rwa [div_le_iff₀ hq, inv_pow, inv_mul_eq_div, le_div_iff₀ this]
theorem aux_sym_182 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith [h.aux_sym_1946])
  have aux_sym_7635 : s.J⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) h.aux_sym_1946
  refine ⟨pow_nonneg i0 _, ?_⟩; rw [pow_succ]
  nlinarith [mul_nonneg (pow_nonneg i0 a) (by linarith : 0 ≤ 1 - 10 * s.J⁻¹)]
theorem aux_le_lem_10697 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast h.fld_898) n.le_succ
theorem aux_le_lem_748 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.aux_decl_53 n C₀ (k + 1) := by
  have : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith [h.aux_sym_1946])
  nlinarith [h.aux_sym_3613 k, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)]
theorem aux_le_lem_7587 (k : ℕ) : (p : ℝ) ^ n / s.aux_decl_53 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  have : 0 ≤ s.J ^ 5 := by have := h.aux_le_lem_2037; positivity
  refine h.aux_le_lem_62 (Nat.cast_pos.2 (NeZero.pos _)) ?_
  nlinarith [h.aux_sym_3613 k, mul_le_mul_of_nonneg_right h.aux_le_lem_10697 this,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (n + 1)) this]

end aux_sym_25

end aux_sym_4249.aux_sym_1256.AuxNs1721
