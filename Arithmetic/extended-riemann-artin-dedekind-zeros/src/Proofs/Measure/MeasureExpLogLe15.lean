module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasurableMeasureZmodMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs4689

theorem exp_log_le_lem_7 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, aux_sym_637 β r < (P : ℕ) ∧ 3 * aux_sym_9400 h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ aux_decl_165 (P : ℕ)) ∧
      Real.exp (logDef_79 η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) * Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤
        aux_sym_7357.aux_decl_302 sc 1 * (3 * aux_sym_9400 h * aux_sym_3513 β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc hN hR P hP
  have hE := hR.env
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.fld_2271
  have h_step_7459 : 0 < h := hN.h_pos
  have hη := hN.fld_2681
  have h_step_42797 : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.fld_1526]
    linarith [hR.fld_472]
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_7601 : Θ ≤ sc.T := (le_self_pow₀ h_step_36657 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.fld_1300
  have h_step_6216 : sc.T ^ 10 ≤ h := hE.aux_sym_10381
  have h_step_32167 : sc.T ≤ h := (le_self_pow₀ aux_sym_9572 (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_6216
  have h_step_17128 : 1 ≤ h * sc.T := by nlinarith
  have h_step_33684 : h * sc.T ≤ sc.lo := (le_self_pow₀ h_step_17128 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.aux_sym_4805
  have h_step_40367 : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left h_step_49552 h_step_7459.le
  have h_step_10751 : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.aux_sym_7862 P hP).1
    exact_mod_cast this
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.aux_sym_7862 P hP).2
    exact_mod_cast this
  have h_step_24321 : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have h_step_266 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_step_25955 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := h_step_266.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.aux_sym_4968.trans aux_sym_7601) hEpos.le
  have aux_sym_10464 : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ aux_sym_9572 (show 2 ≤ 10 by norm_num)
    nlinarith
  have aux_sym_8976 : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left h_step_25955 h_step_41466.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right aux_sym_10464 hEpos.le
  have h_step_660 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 h_step_43370
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.log_fld_55
  refine ⟨?_, ?_, by linarith, ?_, ?_, h_step_660, ?_⟩
  · have : ((aux_sym_637 β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.fld_2346]
    exact_mod_cast this
  · unfold aux_sym_9400
    linarith
  · intro μ h1 h2
    rw [w.aux_sym_545.1]
    exact ⟨by linarith, by linarith⟩
  · have h_step_50033 : η ≤ 1 / 2000 := by linarith [hN.fld_1681, hN.fld_1526]
    have hk : ((logDef_79 η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold logDef_79
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have aux_sym_4200 : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((logDef_79 η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have h_step_30705 : ((aux_sym_637 β r : ℕ) : ℝ) ≤ sc.T := hR.fld_2346.trans aux_sym_7601
    have h_step_55831 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have h_step_34627 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_step_660.trans aux_sym_7601
    have h_step_1806 : aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n =
          (((aux_sym_637 β r : ℕ) : ℝ) + 1) * ((aux_sym_637 β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold aux_decl_862
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((aux_sym_637 β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((aux_sym_637 β r : ℕ) : ℝ) + 1) * ((aux_sym_637 β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((aux_sym_637 β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((aux_sym_637 β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 h_step_30705 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA h_step_34627 h_step_55831 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos h_step_41466 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt h_step_1806
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) * Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (aux_sym_4585 Φ β r) : ℝ) + 1) * Real.sqrt (aux_decl_862 (P : ℕ) (aux_sym_637 β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have h_step_2075 : sc.T⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 1 := by
      unfold aux_sym_7357.aux_decl_302
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h_step_36804 : (1 : ℝ) ≤ ((aux_sym_3513 β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.fld_2639
      unfold aux_sym_3513
      push_cast
      linarith [(Nat.cast_nonneg (aux_sym_637 β r) : (0 : ℝ) ≤ _)]
    have aux_sym_10106 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have h_step_10246 : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := h_step_6216
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h_step_41466]
      nlinarith
    have hA : 4 * h ≤ 3 * aux_sym_9400 h * ((aux_sym_3513 β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((aux_sym_3513 β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_step_36804 h_step_7459.le
      unfold aux_sym_9400
      nlinarith
    have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by
      unfold aux_sym_7357.aux_decl_302
      exact Real.rpow_nonneg h_step_41466.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ aux_sym_7357.aux_decl_302 sc 1 * (3 * aux_sym_9400 h * ((aux_sym_3513 β r : ℕ) : ℝ)) :=
        mul_le_mul h_step_2075 hA (by linarith) h_step_45179

end aux_sym_10207.AuxNs200.AuxNs1915
