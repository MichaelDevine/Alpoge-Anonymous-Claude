module

public import Proofs.Measure.MeasureIntegralComplexEq12
public import Proofs.Measure.MeasureIntegrableIntegralEq57
public import Proofs.Measure.MeasurableMeasureIntegrableLe74
public import Proofs.Measure.MeasurableMeasureIntegrableLe42
public import Proofs.Measure.MeasureIntegralComplexLe12
public import Proofs.Measure.MeasureIntegrableIntegral60
public import Proofs.Measure.MeasurableMeasureIntegrable84
public import Proofs.Measure.MeasureComplexContinuousLe
public import Proofs.Measure.MeasurableMeasureIntegralNeZero5
public import Proofs.General.ExpLogEnnrealLe3

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem AuxNs208.of_sum_lem_14 (D : AuxNs208 sh) (hq : logFinsetCardDef_9 sh) (h_step_45126 : aux_sym_9833.AuxNs6334 sh)
    (h0 : ∑ σ : G, D.aux_sym_153 0 σ = 0) (γ : ℝ) : complexSumDef_73 (D.aux_sym_153 γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, aux_sym_9729, T1, hT⟩ := D.measure_complex_le_of_sum_lem h0 hγ
  obtain ⟨C0, aux_sym_9176, h_step_37383⟩ := measure_integral_ne_zero_of_complex_lem hq h_step_45126 γ ψ hψ
  obtain ⟨aux_sym_1951, aux_sym_10051⟩ := integral_norm_le_lem_2 (G := G)
  have hA : 0 ≤ D.normSumDef_2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨aux_sym_9724, h_step_22640, h_step_54823⟩ := ennreal_le_lem_25 hκ D.normSumDef_2 aux_sym_9729 hA
  have h_step_33313 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, aux_sym_5187, h_step_49902⟩ :=
    D.norm_ennreal_ne_zero_lem (aux_sym_9724 / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have h_step_47054 : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h_step_8699 : (0 : ℝ) < m := by linarith
  have h_step_12318 : 4 ≤ m := by exact_mod_cast h_step_47054.le
  have h_step_35915 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ aux_sym_5187] at h1
    rw [div_le_iff₀ h_step_8699]
    linarith
  obtain ⟨e1, he1, h_step_25600⟩ := D.norm_ennreal_ne_zero_lem (aux_sym_9724 / (4 * (C0 * m) ^ 2)) (by positivity)
  have h_step_49034 : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := h_step_37383 m (min e1 (1 / (4 * (m : ℝ)))) h_step_12318 h_step_49034 (min_le_right _ _)
  obtain ⟨aux_sym_7783, h_step_12434⟩ := integral_sum_le_lem_6 h_step_45126 K0
  obtain ⟨ε, hε, h_step_12429, δ, hδ, aux_sym_8380, h_step_26140, hfin⟩ :=
    log_le_lem_702 hκ aux_sym_9729 A' C1 ((|aux_sym_7783| + 1 / (2 * Real.pi) * |aux_sym_1951|) * C0)
  obtain ⟨T, h_step_23329, F, aux_sym_918, aux_sym_3199, h_step_14620, hF0, aux_sym_4641, h_step_31253, hPi, hP1, hP2, h_step_30468⟩ :=
    hK ε δ (max aux_sym_8380 T1) hε h_step_12429 hδ
  have aux_sym_4786 : aux_sym_8380 ≤ T := le_trans (le_max_left _ _) h_step_23329
  have aux_sym_9572 : T1 ≤ T := le_trans (le_max_right _ _) h_step_23329
  obtain ⟨h_step_7411, h_step_34892⟩ := hfin T aux_sym_4786
  have h_step_41466 : 0 < T := by linarith
  have h_step_13578 : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 h_step_41466.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, aux_sym_6035, h_step_1054⟩, h_step_44884⟩ := hT T (2 * ε * T) aux_sym_9572 h_step_7411 h_step_13578
  set u0 := 2 * ε * T with hu0
  set aux_sym_1872 := logDef_16 u0 T with aux_sym_6184
  have h_step_19939 : 0 ≤ aux_sym_1872 := by
    rw [aux_sym_6184]
    unfold logDef_16
    have : 0 ≤ T / u0 := div_nonneg h_step_41466.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set aux_lem_21176 := integralSumDef_3 T (expDef_29 F) * aux_sym_127 T (expDef_29 F) / Fintype.card G with h_step_19977
  have h_step_9198 : 0 < min (min δ0 (1 / 4)) (1 / (T * (|aux_lem_21176| + 1))) :=
    lt_min (lt_min aux_sym_6035 (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|aux_lem_21176| + 1))) with h_step_54848
  have aux_sym_6898 : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_step_24387 : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h_step_3300 : δ' ≤ 1 := by linarith
  have h_step_952 : δ' * T * |aux_lem_21176| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|aux_lem_21176| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|aux_lem_21176| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg aux_lem_21176]
  have hE := D.integral_norm_lem_4 h_step_45126 h_step_41466 h_step_9198 h_step_24387 h_step_14620
  have h_step_50477 := h_step_12434 T δ' F h_step_41466 h_step_9198.le h_step_14620 hF0
  have h_step_8966 := aux_sym_10051 T δ' F h_step_41466 h_step_9198 h_step_24387 h_step_14620
  have h_step_11635 := integral_exp_le_lem_19 h_step_41466.le h_step_9198.le h_step_14620 hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_step_237 : Real.exp (-(δ' * T)) * aux_lem_21176 ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [h_step_19977, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h_step_11635 hG.le
  have aux_sym_4200 := exp_le_lem_188 (x := δ' * T) (r := aux_lem_21176) (by positivity) h_step_952
  have h_step_23262 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg h_step_41466.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * aux_sym_1872 := by positivity
  have h_step_54145 := h_step_25600 (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * aux_sym_1872) T δ' aux_sym_918 h_step_49034 (min_le_left _ _)
    hM1 h_step_9198 h_step_3300 (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * aux_sym_1872 := by positivity
  have h_step_24713 := h_step_49902 (1 / (m : ℝ)) (C0 * (1 + |γ|) * aux_sym_1872) T δ' aux_sym_3199 (by positivity) h_step_35915 hM2
    h_step_9198 h_step_3300 (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have aux_sym_1386 : aux_sym_9724 / (4 * (C0 * m) ^ 2) * (C0 * m * aux_sym_1872) ^ 2 = aux_sym_9724 / 4 * aux_sym_1872 ^ 2 := by
    field_simp
  have aux_sym_5010 : aux_sym_9724 / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * aux_sym_1872) ^ 2 = aux_sym_9724 / 4 * aux_sym_1872 ^ 2 := by
    field_simp
  rw [aux_sym_1386] at h_step_54145
  rw [aux_sym_5010] at h_step_24713
  have h_step_18094 : D.integralNormEnnrealDef T δ' (aux_sym_918 + aux_sym_3199) ≤
      2 * ENNReal.ofReal (aux_sym_9724 / 4 * aux_sym_1872 ^ 2) + 2 * ENNReal.ofReal (aux_sym_9724 / 4 * aux_sym_1872 ^ 2) :=
    le_trans (D.le_of_measure_lem_5 (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have h_step_27221 := h_step_44884 δ' h_step_9198 h_step_3300
  have aux_sym_2202 := h_step_54823 aux_sym_1872 _ _ h_step_27221 h_step_18094
  have hne1 : D.integralNormEnnrealDef T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_27221
  have hne2 : D.integralNormEnnrealDef T δ' (aux_sym_918 + aux_sym_3199) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) h_step_18094
  have h_step_47360 : F = target γ ψ u0 T + (aux_sym_918 + aux_sym_3199) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [h_step_31253 τ u]
    ring
  have h_step_17982 := D.le_of_measure_lem_9 (P := aux_sym_918 + aux_sym_3199) h_step_9198 hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← h_step_47360] at h_step_17982
  have h_step_34330 : D.integralSumDef_2 T δ' F ≤ -(κ * aux_sym_1872 ^ 2) + aux_sym_9729 * (aux_sym_1872 + u0) + κ / 4 * aux_sym_1872 ^ 2 := by
    have h1 := (abs_le.mp h_step_17982).2
    have h2 := h_step_1054 δ' h_step_9198 aux_sym_6898
    linarith
  have h_step_23083 : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left h_step_8966 h_step_23083.le
  have hA2 := mul_le_mul_of_nonneg_left h_step_34330 h_step_23083.le
  have hS : aux_sym_7783 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (aux_sym_1951 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|aux_sym_7783| + 1 / (2 * Real.pi) * |aux_sym_1951|) * C0 * u0 := by
    have e1 : aux_sym_7783 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |aux_sym_7783| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_23262)
        (mul_le_mul_of_nonneg_left aux_sym_4641 (abs_nonneg _))
    have e2 : aux_sym_1951 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |aux_sym_1951| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) h_step_23262)
        (mul_le_mul_of_nonneg_left aux_sym_4641 (abs_nonneg _))
    have aux_sym_7858 := mul_le_mul_of_nonneg_left e2 h_step_23083.le
    linarith
  have s1 : aux_lem_21176 - 1 + 1 / (2 * Real.pi) * -(aux_sym_1951 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * aux_sym_1872 ^ 2) + aux_sym_9729 * (aux_sym_1872 + u0) + κ / 4 * aux_sym_1872 ^ 2) ≤
      integralPrimeExpDef sh 0 T δ' (expDef_29 F) := by
    rw [hE]
    linarith [h_step_237, aux_sym_4200, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * aux_sym_1872 ^ 2 ≤ 1 + 1 / (2 * Real.pi) * aux_sym_9729 * (aux_sym_1872 + u0) +
      (integralPrimeLogDef_2 sh K0 T (expDef_29 F) - aux_lem_21176) +
      (aux_sym_7783 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (aux_sym_1951 * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, h_step_50477]
  linarith [s2, h_step_30468, hS, h_step_34892]

end aux_sym_10207
