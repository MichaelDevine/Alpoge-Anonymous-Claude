module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77

open Classical

theorem aux_le_lem_9654 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem log_nnreal_le_lem_5 (aux_sym_9258 aux_sym_10075 : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : AuxStruct286) (h η ε₁ : ℝ) (r κ h_step_2443 M : ℕ),
    LogStruct c Θ sc h η M → M = h_step_2443 * κ * (r + 1) → 1 ≤ r → 1 ≤ h_step_2443 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ aux_sym_9258 ∧ (κ : ℝ) ≤ max Θ aux_sym_9258 ∧ ε₁⁻¹ ≤ max Θ aux_sym_9258 ∧ Real.log sc.Y ≤ max Θ aux_sym_9258 ∧ 100 ≤ max Θ aux_sym_9258 ∧
      (aux_sym_9258 : ℝ) ≤ max Θ aux_sym_9258 ∧ max Θ aux_sym_9258 ^ aux_sym_10075 ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ aux_sym_9258 ^ aux_sym_9258 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (h_step_2443 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(aux_sym_9258 + 1) * (aux_sym_10075 + aux_sym_9258 + 1) + 3001, fun c hc Θ sc h η ε₁ r κ h_step_2443 M hS hM hr h_step_22317 hε0 aux_sym_3785 h_step_49939 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_986 : Θ ^ c ≤ sc.T := hS.pow_le
  have h_step_18305 : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ h_step_36657 hn).trans h_step_986
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ h_step_36657).trans h_step_986
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using h_step_18305 1 (by omega)
  have h_step_23329 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_36435 : sc.T ≤ h := h_step_23329.trans hh
  have aux_sym_8602 : 0 ≤ h := by linarith
  have h_step_42554 : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 aux_sym_3785
    simpa using this
  have h_step_9480 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have h_step_51308 : 0 < h_step_2443 * κ := Nat.mul_pos (by omega) (by omega)
  have h_step_25810 : κ ≤ M := by
    rw [hM]
    calc κ ≤ h_step_2443 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ h_step_2443 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) h_step_51308
  have h_step_40366 : h_step_2443 ≤ M := by
    rw [hM]
    calc h_step_2443 ≤ h_step_2443 * κ := Nat.le_mul_of_pos_right h_step_2443 (by omega)
      _ ≤ h_step_2443 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_step_45788 : (M : ℝ) ≤ Θ := hS.names
  have h_step_8765 : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) h_step_45788
  have h_step_14765 : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_25810) h_step_45788
  have h_step_4250 : (h_step_2443 : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_40366) h_step_45788
  have h_step_53334 : Θ ≤ max Θ (aux_sym_9258 : ℝ) := le_max_left _ _
  have h_step_39854 : (aux_sym_9258 : ℝ) ≤ max Θ (aux_sym_9258 : ℝ) := le_max_right _ _
  have h_step_38585 : 0 ≤ max Θ (aux_sym_9258 : ℝ) := by linarith
  have h_step_34639 : (aux_sym_9258 : ℝ) ≤ Θ ^ (aux_sym_9258 + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (aux_sym_9258 + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (aux_sym_9258 : ℝ) := Nat.cast_nonneg aux_sym_9258
    nlinarith
  have h_step_54183 : Θ ≤ Θ ^ (aux_sym_9258 + 1) := by simpa using pow_le_pow_right₀ h_step_36657 (show 1 ≤ aux_sym_9258 + 1 by omega)
  have h_step_4625 : max Θ (aux_sym_9258 : ℝ) ≤ Θ ^ (aux_sym_9258 + 1) := max_le h_step_54183 h_step_34639
  have h_step_23672 : ∀ n : ℕ, n ≤ aux_sym_10075 + aux_sym_9258 + 1 → max Θ (aux_sym_9258 : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (aux_sym_9258 : ℝ) ^ n ≤ (Θ ^ (aux_sym_9258 + 1)) ^ n := pow_le_pow_left₀ h_step_38585 h_step_4625 n
      _ = Θ ^ ((aux_sym_9258 + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := h_step_18305 _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have aux_sym_5417 : Real.log sc.Y ≤ max Θ (aux_sym_9258 : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.fld_2754
      have := hS.aux_sym_4386
      nlinarith
  have aux_sym_10464 : 2 * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 ≤ sc.T := by
    calc 2 * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 ≤ max Θ (aux_sym_9258 : ℝ) * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 := by gcongr; linarith
      _ = max Θ (aux_sym_9258 : ℝ) ^ (aux_sym_9258 + 1) := by ring
      _ ≤ sc.T := h_step_23672 _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 := by
      have := pow_nonneg h_step_38585 aux_sym_9258
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (aux_sym_9258 : ℝ) ^ aux_sym_9258 ≤ sc.T / 2 by linarith) aux_sym_8602
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) aux_sym_8602
    nlinarith
  have h_step_18002 : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact h_step_18305 _ (by omega)
  have h_step_10790 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact h_step_18305 _ (by omega)
  have h_step_14999 := aux_le_lem_9654 (by positivity) (by norm_num) h_step_18002
  have h_step_6901 := aux_le_lem_9654 (by positivity) (by norm_num) h_step_10790
  push_cast at h_step_14999 h_step_6901
  refine ⟨h_step_8765.trans h_step_53334, h_step_14765.trans h_step_53334, h_step_49939.trans h_step_53334, aux_sym_5417, hΘ.trans h_step_53334, h_step_39854, h_step_23672 aux_sym_10075 (by omega), hR,
    h_step_8765.trans aux_sym_7601, h_step_4250.trans aux_sym_7601, h_step_9480, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have h_step_37268 : 2 * Θ ≤ Θ * Θ := by nlinarith
    have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul h_step_45788 h_step_37268 (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := h_step_6901

end aux_sym_10207.AuxNs259.AuxNs6601
