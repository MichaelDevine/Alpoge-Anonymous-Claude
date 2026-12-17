module

public import Proofs.Topology.ZmodFilterLog6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1530.LogNnrealNs3

open aux_sym_9833

theorem le_of_log_lem_22 {ce C c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h η ε Θ : ℝ} {m κ kl aux_sym_2565 N R : ℕ}
    (hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (nnrealDef_219 h : ℝ) ∧ (nnrealDef_219 h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(nnrealDef_219 h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (aux_sym_2554 cf : ℕ) (β : ℝ), aux_sym_2554 ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (aux_sym_2554 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.aux_sym_4392
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_step_49552
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) h_step_49552
  have hh : 0 < h := hS.hh
  have aux_sym_10464 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega : 2 ≤ c)).trans hs.fld_2143
  have h_step_6216 : sc.T ≤ h := by nlinarith
  have h_step_36435 : h ≤ h * sc.T := by nlinarith
  have h_step_55289 : 100 * h ≤ h * sc.T := by nlinarith
  have h_step_17128 : 1 ≤ h * sc.T := by nlinarith
  have h_step_33416 : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ h_step_17128 hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.aux_sym_7409
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_step_5984 : sc.lo ≤ sc.Y := le_trans (sc.aux_sym_7862 P hP).1 (sc.aux_sym_7862 P hP).2
  have h_step_44954 : (h * sc.T) ^ c ≤ sc.Y := hs.aux_sym_4805.trans h_step_5984
  have hY : h * sc.T ≤ sc.Y := h_step_33416.trans h_step_44954
  have h_step_40752 : 1 ≤ sc.Y := by linarith
  have h_step_33655 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.aux_sym_1418
  have h_step_29079 : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ h_step_40752 hn1
  have h_step_37854 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_step_33655.le _
  have hG : h * sc.T ≤ sc.G := h_step_33416.trans hs.fld_2759
  have h_step_41708 : h ≤ sc.G := h_step_36435.trans hG
  have h_step_298 : (100 : ℝ) ≤ sc.G := h_step_49552.trans sc.aux_sym_10381
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_41210 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 hc).trans hS.fld_2450
  have aux_sym_7601 : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ h_step_36657 hc1 : Θ ≤ Θ ^ c).trans hS.fld_2450
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_step_23845 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_step_23845 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le h_step_41210
  have h_step_7507 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ h_step_23845
    nlinarith
  have h_step_35208 : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos h_step_33655 (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (nnrealDef_219 h : ℝ) = 2 / 5 * h := by
    unfold nnrealDef_219
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.fld_690]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.fld_2815
    nlinarith
  · have hm := hS.fld_2815
    have hk := hS.fld_1792
    have aux_sym_6142 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_step_23845
    linarith
  · have hτ : 0 < sc.τ := sc.aux_sym_3445
    have h_step_37908 : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.fld_2550 hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ h_step_40752 (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left h_step_37908 h_step_37854
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le h_step_37854)
    have aux_sym_838 : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left h_step_35208 hτ.le
    rw [hsplit] at aux_sym_838
    nlinarith [p1, p2, aux_sym_838]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have aux_sym_1323 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_41708 (sq_nonneg sc.G)
      have aux_sym_7858 : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [aux_sym_7858]
      exact this
    have aux_sym_1492 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have h_step_52158 : (κ : ℝ) ≤ sc.G := hS.fld_1792.trans (aux_sym_7601.trans sc.aux_sym_10381)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul h_step_52158 (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro aux_sym_2554 cf β hCf hcf hβ h_step_51269
    have h_step_29497 : (aux_sym_2554 : ℝ) ≤ sc.Y := by
      have : (aux_sym_2554 : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.fld_1783]
    have aux_sym_9197 : (aux_sym_2554 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_29497 m).trans (pow_le_pow_right₀ h_step_40752 hS.aux_sym_2600)
    have h_step_16801 : 0 ≤ β * sc.T := mul_nonneg hβ.le aux_sym_4786.le
    have h_step_45884 : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ h_step_16801 hb).trans (one_le_pow₀ h_step_17128)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ h_step_16801 h_step_45884 c)
    have h_step_52102 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (h_step_44954.trans h_step_29079)
    calc (aux_sym_2554 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_9197 h_step_37854) h_step_52102 (pow_nonneg h_step_16801 _) (mul_nonneg h_step_37854 h_step_37854)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := h_step_35208

end aux_sym_10207.Base.AuxNs1530.LogNnrealNs3
