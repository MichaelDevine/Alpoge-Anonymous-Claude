module
public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.LogNnrealDefs4
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

namespace LogNnrealNs6

theorem aux_le_lem_9654 {a b : ℝ} {k : ℕ} (ha : 0 ≤ a) (hk : k ≠ 0) (h : a ^ k ≤ b) :
    a ≤ b ^ ((k : ℝ)⁻¹) := by
  calc a = (a ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hk).symm
    _ ≤ b ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha k) h (by positivity)

end LogNnrealNs6

theorem aux_le_lem_7664 : ∀ c' : ℕ, ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ}
    {M : ℕ}, 1 ≤ x → AuxNs3481 ce c c' B x h_step_41925 Θ sc h η M →
    aux_sym_7357.auxDef_12108 sc ∧ sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ≤ h * sc.T ∧ h * sc.T ≤ sc.lo ∧ sc.lo ≤ sc.Y ∧
      aux_sym_5838.aux_sym_6649 c' h_step_41925 sc h η M ∧ AuxNs207.AuxStruct74 (h * sc.T ^ 2) sc.T sc.T⁻¹ ∧
      Θ ^ c' * aux_sym_7357.aux_decl_302 sc 9 ≤ η ∧ Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) ∧ sc.T ^ c' ≤ h := by
  intro c'
  refine ⟨c' + 20, fun ce hce => ⟨1000000 * (c' + 1), ?_⟩⟩
  intro B x h_step_41925 Θ sc h η M _hx s
  have h_step_20640 : c' ≤ 1000000 * (c' + 1) := by omega
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := s.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_44881 : (100 : ℝ) ≤ h_step_41925 := s.fld_1884
  have h_step_6216 : sc.T ^ (1000000 * (c' + 1)) ≤ h := s.aux_sym_4392.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_6216
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_step_24761 : sc.T ≤ h * sc.T := by nlinarith
  have aux_sym_5406 : ∀ m : ℕ, m ≤ 1000000 * (c' + 1) → Θ ^ m ≤ sc.T := fun m hm =>
    (pow_le_pow_right₀ h_step_36657 hm).trans s.step.pow_le
  have aux_sym_5102 : ∀ k : ℕ, k ≠ 0 → k ≤ 1000000 * (c' + 1) → Θ ≤ sc.T ^ ((k : ℝ)⁻¹) := fun k hk aux_sym_7198 =>
    LogNnrealNs6.aux_le_lem_9654 h_step_23845.le hk (aux_sym_5406 k aux_sym_7198)
  have h_step_14675 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact aux_sym_5102 1000 (by norm_num) (by omega)
  have h_step_25833 : 0 < η := s.fld_2681
  have h_step_16228 : Θ⁻¹ ≤ η := by
    rw [inv_le_comm₀ h_step_23845 h_step_25833]
    exact s.step.eta
  have h_step_962 : (10 : ℝ) ^ 5000 ≤ sc.T := by
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ = (100 : ℝ) ^ 2500 := by rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) hΘ 2500
      _ ≤ sc.T := aux_sym_5406 2500 (by omega)
  have he : ∀ k : ℕ, k ≤ ce → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk => by
    rw [s.aux_sym_4392.aux_sym_3761]
    exact inv_anti₀ (pow_pos aux_sym_4786 k) (pow_le_pow_right₀ aux_sym_9572 hk)
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := by
    refine ⟨h_step_962, ?_, ?_⟩
    · calc (sc.n : ℝ) * Real.log sc.Y ≤ h_step_41925 := s.aux_sym_4386
        _ ≤ Θ := s.fld_583
        _ ≤ _ := h_step_14675
    · rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
      exact he 20 (by omega)
  have h_step_33684 : h * sc.T ≤ sc.lo :=
    (le_self_pow₀ h_step_17128 (by omega : 1000000 * (c' + 1) ≠ 0)).trans s.aux_sym_4392.aux_sym_4805
  have h_step_33416 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_step_17128 h_step_20640
  have h_step_47183 : (sc.T ^ (1000000 * (c' + 1)))⁻¹ ≤ (sc.T ^ c')⁻¹ :=
    inv_anti₀ (pow_pos aux_sym_4786 c') (pow_le_pow_right₀ aux_sym_9572 h_step_20640)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_31412 : aux_sym_5838.aux_sym_6649 c' h_step_41925 sc h η M :=
    { aux_sym_4140 := h_step_50137
      aux_sym_2272 := he c' (by omega)
      fld_2017 := s.aux_sym_4392.fld_2017
      aux_sym_4805 := h_step_33416.trans s.aux_sym_4392.aux_sym_4805
      fld_1990 := h_step_33416.trans s.aux_sym_4392.fld_1990
      fld_1650 := s.aux_sym_4392.fld_1650
      thin := fun P hP => by
        obtain ⟨h1, h2⟩ := s.aux_sym_4392.thin P hP
        refine ⟨h1, h2.trans ?_⟩
        exact mul_le_mul_of_nonneg_left (by linarith [h_step_47183]) (Nat.cast_nonneg _)
      aux_sym_3345 := s.aux_sym_4392.aux_sym_3345
      fld_2759 := h_step_33416.trans s.aux_sym_4392.fld_2759
      fld_1300 := (pow_le_pow_left₀ (by linarith) s.fld_583 c').trans (aux_sym_5406 c' h_step_20640)
      aux_sym_10381 := (pow_le_pow_right₀ aux_sym_9572 h_step_20640).trans h_step_6216
      aux_sym_2731 := s.step.names.trans h_step_14675
      fld_2681 := h_step_25833
      fld_1681 := s.fld_1681
      aux_sym_10458 := (Real.log_le_log aux_sym_4786 h_step_24761).trans s.hT
      log_fld_49 := (le_mul_of_one_le_left (by linarith [sc.log_le_lem_561]) hn1).trans s.aux_sym_4386
      log_fld_55 := s.aux_sym_4386
      fld_2507 := by
        rw [Real.rpow_neg aux_sym_4786.le]
        have h2 : Θ ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
          exact aux_sym_5102 2 (by norm_num) (by omega)
        exact (inv_anti₀ h_step_23845 h2).trans h_step_16228
      fld_2092 := (pow_le_pow_right₀ (aux_sym_9572.trans sc.aux_sym_10381) h_step_20640).trans s.aux_sym_4392.fld_1383 }
  have aux_sym_10464 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hS1 : sc.T ≤ h * sc.T ^ 2 := aux_sym_10464.trans (le_mul_of_one_le_left (by positivity) h_step_23650)
  have aux_sym_2979 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_6216
  have h_step_5876 : AuxNs207.AuxStruct74 (h * sc.T ^ 2) sc.T sc.T⁻¹ :=
    { fld_1307 := h_step_49552.trans hS1
      fld_2679 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_step_962
      fld_526 := hS1
      fld_780 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right aux_sym_2979 (by positivity)
      fld_1423 := (one_div sc.T).le
      fld_2776 := inv_le_one_of_one_le₀ aux_sym_9572
      aux_sym_7314 := ⟨sc.ω, by
        calc (h * sc.T ^ 2) ^ 140 ≤ (h ^ 2 * sc.T ^ 2) ^ 140 :=
              pow_le_pow_left₀ (mul_pos (by linarith) (pow_pos aux_sym_4786 2)).le
                (mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_23650 (by norm_num)) (by positivity)) 140
          _ = (h * sc.T) ^ 280 := by ring
          _ ≤ (h * sc.T) ^ (1000000 * (c' + 1)) := pow_le_pow_right₀ h_step_17128 (by omega)
          _ ≤ sc.ω.Λ := s.aux_sym_4392.fld_1990⟩ }
  have hA : Θ ^ (c' + 1) ≤ sc.T ^ (((19683 : ℕ) : ℝ)⁻¹) :=
    LogNnrealNs6.aux_le_lem_9654 (pow_nonneg h_step_23845.le _) (by norm_num)
      (by rw [← pow_mul]; exact aux_sym_5406 _ (by omega))
  have h_step_38681 : Θ ^ c' * aux_sym_7357.aux_decl_302 sc 9 ≤ η := by
    calc Θ ^ c' * aux_sym_7357.aux_decl_302 sc 9 = Θ ^ c' * (sc.T ^ (((19683 : ℕ) : ℝ)⁻¹))⁻¹ := by
          rw [aux_sym_7357.aux_decl_302, Real.rpow_neg aux_sym_4786.le, show ((1 / 3 : ℝ) ^ 9) = ((19683 : ℕ) : ℝ)⁻¹ by norm_num]
      _ ≤ Θ ^ c' * (Θ ^ (c' + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_step_23845 _) hA) (pow_nonneg h_step_23845.le _)
      _ = Θ⁻¹ := by
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos h_step_23845 c').ne', one_mul]
      _ ≤ η := h_step_16228
  have h_step_11874 : Θ ^ c' ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    rw [show (1 / 10 ^ 5 : ℝ) = ((100000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact LogNnrealNs6.aux_le_lem_9654 (pow_nonneg h_step_23845.le _) (by norm_num)
      (by rw [← pow_mul]; exact aux_sym_5406 _ (by omega))
  exact ⟨h_step_50137, he c' (by omega), h_step_24761, h_step_33684, sc.aux_le_lem_5434, h_step_31412, h_step_5876, h_step_38681, h_step_11874,
    (pow_le_pow_right₀ aux_sym_9572 h_step_20640).trans h_step_6216⟩

end aux_sym_10207.AuxNs200.AuxNs1625
