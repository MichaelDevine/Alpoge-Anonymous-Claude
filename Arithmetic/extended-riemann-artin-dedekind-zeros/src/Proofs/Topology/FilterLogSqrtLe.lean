module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureMatrixZmodEq17
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureDistNnreal2
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureMatrixFilterLe6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs1762

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.AuxNs259 aux_sym_10207.AuxNs829

theorem log_nnreal_le_lem_16 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, aux_sym_9833.integralNnrealFinsetDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AuxNs3805 sc q (a φ),
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) ((R : ℝ) / (nnrealDef_219 h : ℝ)) (aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨aux_sym_2554, hCf⟩ := aux_sym_10207.Filter.AuxNs2631.log_lem_22
  refine ⟨0, fun ce _ aux_sym_8737 => ⟨aux_sym_2554 + aux_sym_8737 + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS e q _ _ _ _ _ a _ _ 𝓔 h_step_45126 _ v aux_sym_6589
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hS.aux_sym_4392.fld_2143
  have h_step_23845 : (0 : ℝ) < Θ := by linarith [hS.aux_sym_1209]
  have h_step_28520 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.aux_sym_1209])
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have := hS.log_fld_11
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg h_step_23650]
  have h_step_2948 : (aux_sym_8737 : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show aux_sym_8737 ≤ C by omega)) hS.fld_1783
  have h_step_8675 : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt h_step_23845.le
    have h_step_37202 : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.aux_sym_1209])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h_step_38994 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h_step_23845)
      rw [Real.log_sqrt h_step_23845.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left h_step_38994 h_step_23845.le
    have a2 := mul_le_mul_of_nonneg_left h_step_37202 (mul_nonneg h_step_23845.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have aux_sym_6438 : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right h_step_23845.le (by linarith)
    linarith
  have h_step_27022 : Real.log ((N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (aux_sym_8737 : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have h_step_37019 : (0 : ℝ) < aux_sym_8737 := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have h_step_20716 : Real.log aux_sym_8737 ≤ Real.log Θ := Real.log_le_log h_step_37019 h_step_2948
      have h_step_24126 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.fld_1792 hS.fld_2815 (Nat.cast_nonneg _) h_step_23845.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul h_step_23845.ne' h_step_23845.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left h_step_20716 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.fld_2815 h_step_28520
      have aux_sym_9222 := mul_le_mul_of_nonneg_left h_step_24126 (Nat.cast_nonneg aux_sym_8737 : (0 : ℝ) ≤ aux_sym_8737)
      have aux_sym_8421 := mul_le_mul_of_nonneg_right h_step_2948 (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.aux_sym_9794]
  have h_step_6475 : 0 < aux_sym_7357.aux_decl_302 sc 5 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_6791 : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hlo : Real.log (aux_sym_7357.aux_decl_302 sc 5)⁻¹ ≤ Θ := by
    unfold aux_sym_7357.aux_decl_302
    rw [Real.log_inv, Real.log_rpow aux_sym_4786]
    linarith [Real.log_nonneg aux_sym_9572]
  have hϖ : (nnrealDef_219 h : ℝ) = 2 / 5 * h := by
    unfold nnrealDef_219
    exact Real.coe_toNNReal _ (by linarith)
  have h_step_47700 : (0 : ℝ) < nnrealDef_219 h := by rw [hϖ]; linarith
  have hR : Θ ^ aux_sym_2554 * (1 + Real.log (aux_sym_7357.aux_decl_302 sc 5)⁻¹) ≤ (R : ℝ) / (nnrealDef_219 h : ℝ) := by
    calc Θ ^ aux_sym_2554 * (1 + Real.log (aux_sym_7357.aux_decl_302 sc 5)⁻¹) ≤ Θ ^ aux_sym_2554 * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.aux_sym_1209]) (pow_nonneg h_step_23845.le _)
      _ = Θ ^ (aux_sym_2554 + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.aux_sym_1209]) (by omega)
      _ ≤ (R : ℝ) / (nnrealDef_219 h : ℝ) := by
          rw [le_div_iff₀ h_step_47700]
          linarith [hS.fld_1518]
  exact hCf w 𝓔 Θ _ hS.aux_sym_1209 hS.fld_1792 hS.fld_2815 h_step_45126.2.2 h_step_27022 (aux_sym_7357.aux_decl_302 sc 5) h_step_6475 h_step_6791 _ hR v aux_sym_6589

end aux_sym_10207.Base.AuxNs1762
