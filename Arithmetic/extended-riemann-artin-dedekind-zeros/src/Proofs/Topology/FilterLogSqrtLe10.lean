module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Polynomial.PolyMatrixLogLe3
public import Proofs.Measure.MeasureDistNnreal8
public import Proofs.Measure.MeasureIntegralDistLe4
public import Proofs.Topology.FilterDistLog2
public import Proofs.Topology.FilterLogNnrealLe7
public import Proofs.Matrix.MatrixDetFilterLe
public import Proofs.General.NnrealLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

set_option maxHeartbeats 800000 in
theorem aux_decl_136 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∃ C : ℕ, ∀ aux_sym_10572 : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N → (R : ℝ) ≤ nnrealDef_219 h * Θ ^ aux_sym_10572 →
      AuxNs243 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (Θ ^ (aux_sym_10572 + C))
        (C * nnrealDef_219 h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨aux_sym_2554, h_step_9274, hf⟩ := FilterDistNs2.log_card_le_lem_85
  obtain ⟨aux_sym_9538, h_step_27467, hu⟩ := AuxNs259.MatrixDetNs15.log_nnreal_le_lem_34
  refine ⟨0, fun ce _ aux_sym_8737 _ => ⟨⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20, fun aux_sym_10572 => ⟨aux_sym_10572 + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 h_step_34279 hR
  have aux_sym_8794 : ((⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20 : ℕ) : ℝ) = (⌈aux_sym_2554⌉₊ : ℝ) + 18 * (⌈aux_sym_9538⌉₊ : ℝ) + aux_sym_8737 + 20 := by
    push_cast; ring
  have h_step_48950 : aux_sym_2554 ≤ (⌈aux_sym_2554⌉₊ : ℝ) := Nat.le_ceil aux_sym_2554
  have h_step_18233 : aux_sym_9538 ≤ (⌈aux_sym_9538⌉₊ : ℝ) := Nat.le_ceil aux_sym_9538
  have hn1 : (0 : ℝ) ≤ (⌈aux_sym_2554⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈aux_sym_9538⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (aux_sym_8737 : ℝ) := Nat.cast_nonneg _
  have h_step_36125 := hS.fld_1783
  rw [aux_sym_8794] at h_step_36125
  have h_step_15885 : aux_sym_2554 ≤ Θ := by linarith
  have h_step_51557 : 18 * aux_sym_9538 ≤ Θ := by linarith
  have h_step_2948 : (aux_sym_8737 : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_6458 : ∀ k : ℕ, k ≤ aux_sym_10572 + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_step_36657 hk).trans hS.fld_2450
  have h_step_35489 : ∀ k : ℕ, k ≤ aux_sym_10572 + 1300 → sc.T ^ k ≤ sc.T ^ (aux_sym_10572 + 1300) := fun k hk =>
    pow_le_pow_right₀ aux_sym_9572 hk
  have h_step_6216 : sc.T ≤ h := (show sc.T ≤ sc.T ^ (aux_sym_10572 + 1300) by simpa using h_step_35489 1 (by omega)).trans hS.aux_sym_4392.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := by linarith
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_17450 : Real.log (h * sc.T) ≤ Θ := hS.log_fld_11
  have h_step_26006 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_17128
  have h_step_10141 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_23650)) h_step_17450
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using h_step_6458 1 (by omega)
  have h_step_8675 : Θ ^ 2 ≤ sc.T := h_step_6458 2 (by omega)
  have h_step_7507 : Θ ^ 3 ≤ sc.T := h_step_6458 3 (by omega)
  have h_step_33110 : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_step_23845.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_step_11874 : Θ ^ 5 ≤ sc.T := h_step_6458 5 (by omega)
  have h_step_53901 : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (nnrealDef_219 h : ℝ) = 2 / 5 * h := by
    rw [nnrealDef_219, Real.coe_toNNReal _ (by positivity)]
  have h_step_44170 : (1 : ℝ≥0) ≤ nnrealDef_219 h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have h_step_29399 : (1 : ℝ) ≤ nnrealDef_219 h := by exact_mod_cast h_step_44170
  have h_step_47700 : (0 : ℝ) < nnrealDef_219 h := by linarith
  have h_step_34786 : (nnrealDef_219 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_step_781 : 1 / (nnrealDef_219 h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_step_47700 aux_sym_4786, hϖ]; linarith
  have h_step_16065 : 1 / (nnrealDef_219 h : ℝ) ≤ 1 := by rw [div_le_one h_step_47700]; exact h_step_29399
  have h_step_24165 : sc.T ≤ 3 * (nnrealDef_219 h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_step_22233 : (m : ℝ) ≤ Θ := hS.fld_2815
  have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
  have h_step_41783 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_step_28972 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.aux_sym_4997]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_step_28972
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.fld_690]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast h_step_41783
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_8977 : Real.log N ≤ Θ := hS.aux_sym_9794
  have h_step_2706 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_step_32325 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_step_9480 hm1
  have h_step_33683 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_step_32325
  have h_step_13031 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul h_step_14765 h_step_22233 (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have h_step_21770 := NnrealNs3.aux_le_lem_5946 hΘ hn3 h_step_2948 hm1 h_step_22233 h_step_9480 h_step_14765 h_step_2706 h_step_8977 h_step_33683 h_step_13031
  have h_step_33463 : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (aux_sym_8737 : ℝ) + 2) h_step_33683
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (aux_sym_8737 : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, h_step_15412⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have h_step_2389 : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1 := by
    rw [h_step_15412]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [h_step_15412]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1)
  have h_step_40464 : σ ≤ Θ ^ 3 := by
    rw [h_step_15412]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt h_step_21770
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have h_step_52940 : σ ≤ sc.T := h_step_40464.trans h_step_7507
  have h_step_7117 : σ ≤ sc.T ^ 2 := h_step_52940.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have hcard : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ σ ^ 2 := by
    rw [h_step_2389]
    have := FilterLogNs4.log_le_lem_513 aux_sym_8737 𝓔 N hS.m_pos h_step_41783 h_step_34279
    linarith
  have h_step_23814 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 aux_sym_9572)
  have h_step_36866 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) aux_sym_4786) (mul_le_mul_of_nonneg_right h_step_52940 aux_sym_4786.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul aux_sym_4786.ne' aux_sym_4786.ne'
    linarith
  have h_step_4520 : AuxStruct74 ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    NnrealNs3.aux_sym_7415 h_step_53901 h_step_6216 ⟨sc.ω, (pow_le_pow_right₀ h_step_17128 (by omega)).trans hS.aux_sym_4392.fld_1990⟩
  have aux_sym_10051 : aux_sym_2554 * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_step_15885 (by linarith) (by positivity) (by linarith)
  have h_step_31440 : 0 ≤ aux_sym_2554 * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have h_step_11499 : aux_sym_2554 * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨aux_sym_3135, h_step_21693⟩ : ∃ aux_sym_3135 : ℝ, aux_sym_3135 = aux_sym_2554 * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_1382, h_step_32111⟩ : ∃ aux_sym_1382 : ℝ, aux_sym_1382 = aux_sym_2554 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨aux_sym_5163, h_step_50481⟩ : ∃ aux_sym_5163 : ℝ, aux_sym_5163 = aux_sym_2554 * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have h_step_21611 : 0 ≤ aux_sym_3135 := by
    rw [h_step_21693]; exact mul_nonneg (mul_nonneg h_step_31440 (by linarith)) (by linarith)
  have h_step_10338 : aux_sym_3135 ≤ Θ ^ 7 := by
    rw [h_step_21693]; exact NnrealNs3.aux_le_lem_3952 hΘ h_step_31440 h_step_11499 (by linarith) h_step_40464 h_step_23814 h_step_36866
  have h_step_34078 : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_step_40973 : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [h_step_34078]; linarith
  have h_step_256 : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_step_12023 : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [h_step_34078]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left h_step_256 (by positivity)
      _ = sc.T ^ 13 := by ring
  have h_step_18322 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) h_step_40973
  have h_step_22527 : aux_sym_2554 * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have h_step_48117 : 0 ≤ aux_sym_1382 := by
    rw [h_step_32111, mul_assoc]; exact mul_nonneg h_step_31440 h_step_18322
  have hDz : aux_sym_1382 ≤ sc.T ^ 14 := by
    rw [h_step_32111]
    calc aux_sym_2554 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (aux_sym_2554 * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul h_step_22527 h_step_12023 h_step_18322 (by positivity)
      _ = sc.T ^ 14 := by ring
  have h_step_10087 : 0 < sc.T⁻¹ := inv_pos.mpr aux_sym_4786
  have h_step_46969 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
  have h_step_8000 : 0 ≤ aux_sym_5163 := by rw [h_step_50481]; exact mul_nonneg h_step_31440 h_step_10087.le
  have h_step_16488 : aux_sym_5163 ≤ 1 := by
    rw [h_step_50481]
    calc aux_sym_2554 * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right h_step_22527 h_step_10087.le
      _ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have h_step_24151 : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := NnrealNs3.aux_le_lem_3936 h_step_53901 h_step_6216
  have h_step_19816 : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ aux_sym_9572 (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) h_step_23650).trans
        (le_mul_of_one_le_left (mul_nonneg aux_sym_8602.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : AuxNs829.AuxNs269, AuxNs243 (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) aux_sym_3135 aux_sym_1382 aux_sym_5163 ∧
      aux_sym_1607 (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) ≤ m * σ := by
    intro v
    rw [h_step_21693, h_step_32111, h_step_50481]
    refine hf w h_step_4520 v (finsetDef_400 𝓔 N) σ hσ1 h_step_7117 hcard ?_ ?_
    · rw [← h_step_21693]; exact h_step_10338.trans ((h_step_6458 7 (by omega)).trans (le_self_pow₀ aux_sym_9572 (by norm_num)))
    · rw [← h_step_32111]; exact hDz.trans (h_step_19816.trans h_step_24151)
  have h_step_17192 : (nnrealDef_219 h : ℝ) * Θ ^ (⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20) ≤ R := hS.fld_1518
  have h_step_54763 : Θ ^ 8 ≤ Θ ^ (⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_24167 : Θ ^ 8 ≤ sc.T := h_step_6458 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20) := one_le_pow₀ h_step_36657
    exact (one_le_mul_of_one_le_of_one_le h_step_29399 a).trans h_step_17192
  have h_step_29140 : Θ ^ aux_sym_10572 ≤ sc.T := h_step_6458 aux_sym_10572 (by omega)
  have h_step_5519 : (R : ℝ) / nnrealDef_219 h ≤ Θ ^ aux_sym_10572 := by
    rw [div_le_iff₀ h_step_47700]; linarith
  have h_step_45067 : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul h_step_34786 h_step_29140 (by positivity) (by linarith))
  have h_step_8636 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have h_step_31939 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos aux_sym_8602 aux_sym_4786).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have h_step_40940 : (R : ℝ) * Real.log (6 * R) / nnrealDef_219 h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / nnrealDef_219 h = (R / nnrealDef_219 h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (h_step_5519.trans h_step_29140) (by linarith) h_step_8636 (by linarith)
  have h_step_12390 : (0 : ℝ) ≤ m * σ := by positivity
  have h_step_31800 : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have h_step_21700 : ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := NnrealNs3.aux_le_lem_7501 h_step_31800 h_step_8000 h_step_16488
  have h_step_35966 : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul h_step_22233 h_step_40464 (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ h_step_12390 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) = 10 * aux_sym_1382 := by
    simp [Fin.sum_univ_three, aux_sym_1160, aux_sym_4323]; ring
  have h_step_44351 : aux_sym_9538 ≤ sc.T := by linarith
  have hc1 : (nnrealDef_219 h : ℝ) * (4 * aux_sym_3135 + 4 * aux_sym_5163 + 2) + 4 ≤ R :=
    NnrealNs3.aux_le_lem_10536 h_step_29399 h_step_21611 h_step_10338 h_step_8000 h_step_16488 hΘ h_step_54763 h_step_17192
  have aux_sym_514 : (R : ℝ) / nnrealDef_219 h + 4 * aux_sym_3135 + 4 * aux_sym_5163 + 10 ≤ sc.T ^ 2 :=
    NnrealNs3.aux_le_lem_6076 hT (h_step_5519.trans h_step_29140) h_step_10338 h_step_16488 h_step_24167 hΘ
  have hV : (nnrealDef_219 h : ℝ) * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul h_step_34786 a (by positivity) aux_sym_8602.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : aux_sym_9538 * (∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) +
      nnrealDef_219 h * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 + R * Real.log (6 * R) / nnrealDef_219 h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine NnrealNs3.aux_le_lem_9741 (by linarith) h_step_44351 hDz hV h_step_40940 h_step_12023 hT h_step_23650 ?_ h_step_24151
    have a : 0 ≤ (nnrealDef_219 h : ℝ) * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / nnrealDef_219 h :=
      div_nonneg (mul_nonneg (by positivity) h_step_8636) h_step_47700.le
    linarith
  have h_step_30410 := (hu w h_step_4520 (nnrealDef_219 h) h_step_44170 R (fun v => auxDef_66 (w := w) m v (finsetDef_400 𝓔 N)) (fun _ => aux_sym_1382)
    h_step_21611 h_step_8000 h_step_12390 (fun _ => h_step_48117) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 aux_sym_514 hc3).1
  have aux_sym_5044 : aux_sym_5163 + sc.T⁻¹ + 1 / (nnrealDef_219 h : ℝ) ≤ 3 := by linarith
  have h_step_37854 : 0 ≤ aux_sym_5163 + sc.T⁻¹ + 1 / (nnrealDef_219 h : ℝ) := by
    have : 0 ≤ 1 / (nnrealDef_219 h : ℝ) := by positivity
    linarith
  have h_step_5732 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have h_step_2479 : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [h_step_5732]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, h_step_22233, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact NnrealNs3.aux_le_lem_3952 hΘ (by positivity) a (by linarith) h_step_40464 h_step_23814 h_step_36866
  have h_step_43636 : aux_sym_9538 * (aux_sym_5163 + sc.T⁻¹ + 1 / (nnrealDef_219 h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left aux_sym_5044 (by linarith : (0 : ℝ) ≤ aux_sym_9538)
    linarith
  have h_step_33878 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [h_step_5732]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_step_23845.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
  have aux_sym_10464 : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
  have h_step_32113 : 3 * ((R : ℝ) / nnrealDef_219 h) + aux_sym_9538 * (aux_sym_5163 + sc.T⁻¹ + 1 / (nnrealDef_219 h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have h_step_23884 : 3 * ((R : ℝ) / nnrealDef_219 h) + aux_sym_9538 * (aux_sym_5163 + sc.T⁻¹ + 1 / (nnrealDef_219 h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := h_step_6458 7 (by omega)
    linarith
  have h_step_1239 : 0 ≤ ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) := by
    rw [hsum]; linarith
  have h_step_3241 : ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) +
      aux_sym_9538 * (nnrealDef_219 h * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 + R * Real.log (6 * R) / nnrealDef_219 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) ≤
        aux_sym_9538 * ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) :=
      le_mul_of_one_le_left h_step_1239 h_step_27467
    have e : aux_sym_9538 * (∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) +
        nnrealDef_219 h * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 + R * Real.log (6 * R) / nnrealDef_219 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        aux_sym_9538 * ∑ i : Fin 3, (aux_sym_4323 (aux_sym_1160 i) : ℝ) * (fun _ : AuxNs829.AuxNs269 => aux_sym_1382) (aux_sym_1160 i) +
        aux_sym_9538 * (nnrealDef_219 h * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 + R * Real.log (6 * R) / nnrealDef_219 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have h_step_26491 := AuxNs207.log_of_nnreal_card_lem_2 h_step_4520 ((5 : ℝ≥0) * (m : ℝ≥0)) h_step_33878 hσ1 h_step_7117 hcard h_step_32113 h_step_23884 h_step_3241 h_step_30410
  unfold aux_sym_2578 aux_sym_10576
  refine AuxNs207.aux_lem_32701 h_step_26491 ?_ ?_ ?_
  ·
    have aux_sym_5406 : Θ ^ aux_sym_10572 * Θ ^ 8 ≤ Θ ^ (aux_sym_10572 + (⌈aux_sym_2554⌉₊ + 18 * ⌈aux_sym_9538⌉₊ + aux_sym_8737 + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_step_36657 (by omega)
    exact (NnrealNs3.aux_le_lem_8691 hΘ (one_le_pow₀ h_step_36657) h_step_5519 h_step_43636 h_step_2479).trans aux_sym_5406
  ·
    obtain ⟨K, h_step_13652⟩ : ∃ K : ℝ, K = (⌈aux_sym_2554⌉₊ : ℝ) + 18 * (⌈aux_sym_9538⌉₊ : ℝ) + aux_sym_8737 + 20 := ⟨_, rfl⟩
    rw [aux_sym_8794, ← h_step_13652]
    have h_step_30313 : 18 * aux_sym_9538 ≤ K := by rw [h_step_13652]; linarith only [h_step_18233, hn1, hn3]
    have h_step_40294 : (aux_sym_8737 : ℝ) + 2 ≤ K := by rw [h_step_13652]; linarith only [hn1, hn2]
    have h_step_25677 : (20 : ℝ) ≤ K := by rw [h_step_13652]; linarith only [hn1, hn2, hn3]
    have h_step_10798 : Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((aux_sym_8737 : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right h_step_40294 (by positivity)
      have h2 : ((aux_sym_8737 : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right h_step_40294 h_step_33683
      linarith
    have h_step_8519 : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul h_step_25677 hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) h_step_33683
      linarith
    have h_step_6656 : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_9480 (by linarith)) h_step_8519
    have h_step_12701 : (κ : ℝ) * (m + 1) * (Real.log N + (aux_sym_8737 + 2) * m + (aux_sym_8737 + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left h_step_10798 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨aux_sym_4628, h_step_46829⟩ : ∃ aux_sym_4628 : ℝ, aux_sym_4628 = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← h_step_46829] at h_step_12701 h_step_6656 ⊢
    have h_step_40486 : 0 ≤ aux_sym_4628 := by linarith
    have hsq : ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * aux_sym_4628) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left h_step_12701 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← h_step_2389] at b
      linarith
    have hP : aux_sym_9538 * ((nnrealDef_219 h : ℝ) * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2) ≤ K * nnrealDef_219 h * m ^ 2 * aux_sym_4628 := by
      have h0 : (0 : ℝ) ≤ nnrealDef_219 h * ((m : ℝ) ^ 2 * aux_sym_4628) := by positivity
      have h1 : aux_sym_9538 * ((nnrealDef_219 h : ℝ) * ((m : ℝ) * σ + aux_sym_5163 + 1) ^ 2) ≤
          aux_sym_9538 * ((nnrealDef_219 h : ℝ) * (18 * ((m : ℝ) ^ 2 * aux_sym_4628))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq h_step_47700.le) (by linarith)
      have h2 : 18 * aux_sym_9538 * ((nnrealDef_219 h : ℝ) * ((m : ℝ) ^ 2 * aux_sym_4628)) ≤ K * ((nnrealDef_219 h : ℝ) * ((m : ℝ) ^ 2 * aux_sym_4628)) :=
        mul_le_mul_of_nonneg_right h_step_30313 h0
      have e1 : aux_sym_9538 * ((nnrealDef_219 h : ℝ) * (18 * ((m : ℝ) ^ 2 * aux_sym_4628))) = 18 * aux_sym_9538 * ((nnrealDef_219 h : ℝ) * ((m : ℝ) ^ 2 * aux_sym_4628)) := by
        ring
      have e2 : K * ((nnrealDef_219 h : ℝ) * ((m : ℝ) ^ 2 * aux_sym_4628)) = K * nnrealDef_219 h * m ^ 2 * aux_sym_4628 := by ring
      linarith
    have h_step_31347 : aux_sym_9538 ≤ Θ := by linarith
    have hX1 : aux_sym_9538 * ((R : ℝ) * Real.log (6 * R) / nnrealDef_219 h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul h_step_31347 h_step_40940 (div_nonneg (mul_nonneg (by positivity) h_step_8636) h_step_47700.le) (by linarith)
    have hX2 : aux_sym_9538 * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul h_step_31347 h_step_12023 h_step_18322 (by linarith)
    rw [hsum]
    exact NnrealNs3.aux_sym_3638 hDz hP hX1 hX2 h_step_12023 aux_sym_7601 hT (h_step_35489 15 (by omega))
  ·
    rw [h_step_50481, h_step_5732]
    exact NnrealNs3.aux_le_lem_4353 hΘ aux_sym_4786 (by rw [← pow_mul]; exact h_step_6458 200 (by omega)) (by linarith)
      (by linarith) h_step_22233 h_step_31440 aux_sym_10051 h_step_47700 h_step_24165

end aux_sym_10207.Base
