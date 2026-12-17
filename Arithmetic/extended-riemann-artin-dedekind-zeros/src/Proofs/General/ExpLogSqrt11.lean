module
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531.AuxNs5961

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

theorem aux_lem_8738 {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ E' ρ' o' ε' U' δ' : ℝ} (hh : 0 ≤ h) (hE : E ≤ E')
    (hρ : ρ ≤ ρ') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hL : auxDef_14228 w sc h η m f e E ρ o ε lo U δ) : auxDef_14228 w sc h η m f e E' ρ' o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  have hD : logCardSumDef_2 h η m f e E ≤ logCardSumDef_2 h η m f e E' := by
    unfold logCardSumDef_2
    have : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E' :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hR : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ ρ' * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) :=
    mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  obtain ⟨S', hy⟩ := AuxStruct23.mono hD hR ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact of_nnreal_lem_6 hU hδ hS

theorem aux_le_lem_4143 {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ) (X Y : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → X ≤ x ∧ Y ≤ x ^ ϑ := by
  refine ⟨max X (max 1 ((max Y 1) ^ ϑ⁻¹)), fun x hx => ⟨le_trans (le_max_left _ _) hx, ?_⟩⟩
  have h_step_40752 : (0 : ℝ) ≤ max Y 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max Y 1) ^ ϑ⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h0 : 0 ≤ (max Y 1) ^ ϑ⁻¹ := Real.rpow_nonneg h_step_40752 _
  calc Y ≤ max Y 1 := le_max_left _ _
    _ = ((max Y 1) ^ ϑ⁻¹) ^ ϑ := (Real.rpow_inv_rpow h_step_40752 aux_sym_4395.ne').symm
    _ ≤ x ^ ϑ := Real.rpow_le_rpow h0 h1 aux_sym_4395.le

theorem aux_le_lem_3998 {n : ℕ} {h_step_18415 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ h_step_18415) :
    1 ≤ ⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ ∧ (⌈((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * h_step_18415) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) ≤ n := by linarith
  have he : ((n : ℝ) ^ (-h_step_18415))⁻¹ ^ 2 = (n : ℝ) ^ (2 * h_step_18415) := by
    rw [Real.rpow_neg aux_sym_1930, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_1930]
    congr 1; push_cast; ring
  have aux_sym_1561 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * h_step_18415) := Real.one_le_rpow hn1 (by positivity)
  rw [he]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne', ?_⟩
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * h_step_18415) by linarith)
  linarith

theorem log_le_lem_813 {n P : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ P) :
    (n : ℝ) ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) ∧ (2 : ℝ) ^ Nat.clog 2 (n ^ P) ≤ 2 * (n : ℝ) ^ P := by
  have h1 : n ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) := Nat.le_pow_clog (by norm_num) _
  have h_step_38524 : 1 < n ^ P := Nat.one_lt_pow (by omega) (by omega)
  have h2 : 2 ^ (Nat.clog 2 (n ^ P)).pred < n ^ P := Nat.pow_pred_clog_lt_self (by norm_num) h_step_38524
  have hc : 0 < Nat.clog 2 (n ^ P) := Nat.clog_pos (by norm_num) h_step_38524
  have h3 : 2 ^ Nat.clog 2 (n ^ P) ≤ 2 * n ^ P := by
    have e : 2 ^ Nat.clog 2 (n ^ P) = 2 * 2 ^ (Nat.clog 2 (n ^ P)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [e]
    exact Nat.mul_le_mul_left 2 h2.le
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h3

theorem exp_log_le_lem_118 {n : ℕ} {h_step_18415 η : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ h_step_18415) (hη : 0 < η) (h_step_21851 : η ≤ 1) :
    ⌊Real.log ((n : ℝ) ^ (-h_step_18415)) / η⌋ ≤ 0 ∧
      Real.exp (-(((⌊Real.log ((n : ℝ) ^ (-h_step_18415)) / η⌋ : ℤ) : ℝ) * η)) ≤ Real.exp 1 * (n : ℝ) ^ h_step_18415 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) < n := by linarith
  have hl : Real.log ((n : ℝ) ^ (-h_step_18415)) = -(h_step_18415 * Real.log n) := by
    rw [Real.log_rpow aux_sym_1930]; ring
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [hl]
  constructor
  · apply Int.floor_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη.le
  · have hf := Int.lt_floor_add_one (-(h_step_18415 * Real.log n) / η)
    have h1 : -((⌊-(h_step_18415 * Real.log n) / η⌋ : ℝ) * η) < h_step_18415 * Real.log n + η := by
      have := mul_lt_mul_of_pos_right hf hη
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith
    calc Real.exp (-((⌊-(h_step_18415 * Real.log n) / η⌋ : ℝ) * η)) ≤ Real.exp (h_step_18415 * Real.log n + 1) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (n : ℝ) ^ h_step_18415 := by
          rw [Real.exp_add, Real.rpow_def_of_pos aux_sym_1930, mul_comm (Real.log _) h_step_18415]; ring

theorem aux_sym_33 {K C' : ℝ} {n : ℕ} (hK : 1 ≤ K) (hC' : 0 < C') (hn : 1 ≤ n) (hL : 1 ≤ Real.log n) :
    K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n) ≤
        max 6 (K * (2 * C' + 1)) * n ^ 2 * Real.log n ∧
      ((6 * n : ℕ) : ℝ) ≤ max 6 (K * (2 * C' + 1)) * n * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : K * (2 * C' + 1) ≤ max 6 (K * (2 * C' + 1)) := le_max_right _ _
  have aux_sym_3668 : (6 : ℝ) ≤ max 6 (K * (2 * C' + 1)) := le_max_left _ _
  have h0 : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (by linarith)
  have aux_sym_6924 : (n : ℝ) ≤ n ^ 2 * Real.log n := by nlinarith
  constructor
  · calc K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n)
          = K * (2 * C') * (n ^ 2 * Real.log n) + K * n := by ring
      _ ≤ K * (2 * C') * (n ^ 2 * Real.log n) + K * (n ^ 2 * Real.log n) := by nlinarith
      _ = K * (2 * C' + 1) * (n ^ 2 * Real.log n) := by ring
      _ ≤ max 6 (K * (2 * C' + 1)) * (n ^ 2 * Real.log n) := mul_le_mul_of_nonneg_right hm1 h0
      _ = _ := by ring
  · push_cast
    have aux_sym_10106 : (6 : ℝ) * n ≤ 6 * n * Real.log n := by nlinarith
    have h7 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by linarith) (by linarith)
    nlinarith

end aux_sym_10207.AuxNs200.AuxNs5531.AuxNs5961
