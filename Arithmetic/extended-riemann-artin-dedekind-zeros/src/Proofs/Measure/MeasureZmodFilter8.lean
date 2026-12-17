module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.General.LogLe58
public import Proofs.Measure.MeasureFilterExpLe11
public import Proofs.Measure.MeasureFilterDistLe13
public import Proofs.Measure.MeasureZmodFilterLe34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4458

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem of_zmod_log_lem_9 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (h_step_27813 : AuxNs2909 (aux_sym_352 X A)) :
    w.aux_sym_49 (zmodNnrealFinsetDef_17 v ρ₀ (zmodNnrealDef_6 ρ₀ J) (aux_sym_352 X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_8951
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with h_step_6211
  have ha0 : 0 < a := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_22780 : a ^ 1000 = sc.T := by
    rw [h_step_6211, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [h_step_6211, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_47245 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_step_22780, ← pow_mul] at h
    exact absurd aux_sym_8951 (not_le.2 h)
  clear aux_sym_8951
  have aux_sym_4153 : 1 ≤ a := le_trans (by norm_num) h_step_47245
  have h_step_41943 : a ^ 1000 ≤ sc.G := by rw [h_step_22780]; exact sc.aux_sym_10381
  have aux_sym_4939 : 1 ≤ sc.G := le_trans (one_le_pow₀ aux_sym_4153) h_step_41943
  have h_step_22640 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_39170 : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, h_step_30864⟩ := MeasureFilterNs24.log_le_lem_413 (K := (r : ℝ) + ρ₀) h_step_47245 h_step_41943 (by positivity) hr0 (by linarith) h_step_39170
  have h_step_11261 := LogNs14.log_le_lem_224 h_step_47245 h_step_41943 hr0 h_step_22640 h_step_39170
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have h_step_52615 : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left aux_sym_4939 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have h_step_42554 : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_47245 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans h_step_42554 h_step_52615)
  have aux_sym_10652 : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := MeasureFilterNs24.aux_le_lem_9213 ((S₁ ^ 9) ^ 140)
  have h_step_4520 : AuxStruct74 (S₁ ^ 9) S₁ S₁⁻¹ :=
    { fld_1307 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ aux_sym_10652 (by norm_num)))
      fld_2679 := hS1
      fld_526 := le_self_pow₀ aux_sym_10652 (by norm_num)
      fld_780 := pow_le_pow_right₀ aux_sym_10652 (by norm_num)
      fld_1423 := by rw [one_div]
      fld_2776 := inv_le_one_of_one_le₀ aux_sym_10652
      aux_sym_7314 := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => aux_sym_5417 α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_step_44760 : AuxNs243 (zmodNnrealDef_6 ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := MeasureFilterNs12.of_nnreal_card_lem_9 aux_sym_9897 ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ aux_sym_4153 (by norm_num)) h_step_52615
  have h_step_34078 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ aux_sym_10652)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) h_step_34078
      nlinarith
    linarith
  have aux_sym_8683 := MeasureZmodNs100.log_of_zmod_nnreal_lem_4 (q' := Q') h_step_4520 v ρ₀ (by linarith) aux_sym_4153 haS hH h_step_11261 hD h_step_44760
  have happ := aux_sym_8683 (aux_sym_352 X A) h_step_27813
  refine aux_sym_9833.AuxNs1686.aux_sym_49.mono _ happ h_step_11261 hD ?_
  have h_step_36023 : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← h_step_22780, hS₁]
    have h_step_256 : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ aux_sym_4153 (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have aux_sym_10106 : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left h_step_41943 (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have h_step_21241 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right h_step_36023 (inv_nonneg.2 hS0.le)
    have h_step_256 : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 aux_sym_4786]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end aux_sym_10207.aux_sym_86.AuxNs4458
