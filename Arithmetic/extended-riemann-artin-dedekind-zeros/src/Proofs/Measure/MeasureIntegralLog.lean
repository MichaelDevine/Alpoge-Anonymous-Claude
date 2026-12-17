module
public import Proofs.Measure.MeasureEnnrealFinset2
public import Proofs.Measure.MeasurableMeasureIntegrableLe35
public import Proofs.General.AuxEqLemmas45
public import Proofs.Measure.MeasureIntegralFinsetLe3

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789 MeasureTheory Set aux_sym_9833.MeasureIntegralNs14
open scoped ENNReal

def auxDef_1323 (B₁ A a : ℕ) : ℝ := a * logDef_8 B₁ / A

theorem finset_sum_le_lem_26 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |logDef_8 B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (aux_sym_10891 B₁) (auxDef_1323 B₁ A a) μ / μ -
        aux_sym_10891 B₁ / 96 * auxDef_2503 μ| ≤
      (1 + aux_sym_10891 B₁ * logDef_8 B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h_step_26068 : (12 : ℝ) ≤ (aux_sym_10891 B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [aux_sym_10891]; push_cast; linarith
  have hm : (0 : ℝ) < aux_sym_10891 B₁ := by linarith
  have aux_sym_5417 : 0 < Real.log (aux_sym_10891 B₁ : ℝ) := Real.log_pos (by linarith)
  have h_step_54887 : 0 < logDef_8 B₁ := by unfold logDef_8; positivity
  have h_step_40505 : Real.log (aux_sym_10891 B₁ : ℝ) ≤ logDef_8 B₁ := by unfold logDef_8; linarith
  have hf : Antitone fun c => depth (aux_sym_10891 B₁) c μ := aux_lem_27580 hm μ
  have aux_sym_706 : ∀ c, 0 ≤ depth (aux_sym_10891 B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := logDef_8 B₁ / A with h_step_20419
  have hh : 0 ≤ h := by positivity
  have h_step_17840 : (A : ℝ) * h = logDef_8 B₁ := by rw [h_step_20419]; field_simp
  obtain ⟨hR1, h_step_2433⟩ := integral_finset_le_lem_3 hf hh A
  rw [h_step_17840] at hR1 h_step_2433
  set F : ℕ → ℝ := fun k => depth (aux_sym_10891 B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have h_step_46246 : h * T ≤ ∫ c in (0 : ℝ)..logDef_8 B₁, depth (aux_sym_10891 B₁) c μ := hR1
  have h_step_24092 : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have h_step_37257 : ∫ c in (0 : ℝ)..logDef_8 B₁, depth (aux_sym_10891 B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← h_step_24092]; exact h_step_2433
  have hF0 : F 0 ≤ (aux_sym_10891 B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact aux_le_lem_64 hm hμ
  have h_step_44322 : 0 ≤ F A := aux_sym_706 _
  have hint := integrable_lem_105 hm hμ
  have hsplit : ∫ c in Ioi 0, depth (aux_sym_10891 B₁) c μ =
      (∫ c in (0 : ℝ)..logDef_8 B₁, depth (aux_sym_10891 B₁) c μ) +
        ∫ c in Ioi (logDef_8 B₁), depth (aux_sym_10891 B₁) c μ := by
    rw [intervalIntegral.integral_of_le h_step_54887.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h_step_54887.le)),
      Ioc_union_Ioi_eq_Ioi h_step_54887.le]
  have h_step_41444 : 0 ≤ ∫ c in Ioi (logDef_8 B₁), depth (aux_sym_10891 B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => aux_sym_706 c)
  have h_step_15753 := integral_le_of_log_lem (by linarith : (1 : ℝ) ≤ aux_sym_10891 B₁) hμ h_step_40505
  have h_step_25190 := integral_eq_lem_4 hm hμ
  rw [← aux_eq_lem_15265 μ] at h_step_25190
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (aux_sym_10891 B₁) (auxDef_1323 B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, finset_sum_eq_lem_69]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, auxDef_1323, h_step_20419]
    congr 1; push_cast; ring
  rw [hsum]
  have aux_sym_2099 : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have h_step_36023 : (aux_sym_10891 B₁ : ℝ) * logDef_8 B₁ / A = aux_sym_10891 B₁ * h := by rw [h_step_20419]; ring
  rw [aux_sym_2099, h_step_36023]
  have h_step_2030 : |h * T - μ * ((aux_sym_10891 B₁ : ℝ) / 96 * auxDef_2503 μ)| ≤
      (1 + aux_sym_10891 B₁ * h) * min μ 1 := by
    have e : μ * ((aux_sym_10891 B₁ : ℝ) / 96 * auxDef_2503 μ) = ∫ c in Ioi 0, depth (aux_sym_10891 B₁) c μ := by
      rw [h_step_25190]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (aux_sym_10891 B₁ : ℝ) * h * min μ 1 := by positivity
    have h_step_8524 : h * F 0 ≤ h * ((aux_sym_10891 B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have h_step_37801 : 0 ≤ h * F A := mul_nonneg hh h_step_44322
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have aux_sym_7858 : (1 + (aux_sym_10891 B₁ : ℝ) * h) * min μ 1 = min μ 1 + (aux_sym_10891 B₁ : ℝ) * h * min μ 1 := by ring
    have aux_sym_755 : h * ((aux_sym_10891 B₁ : ℝ) * min μ 1 / 8) = (aux_sym_10891 B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [aux_sym_7858]
    constructor <;> linarith
  have aux_sym_6595 : h * (T / μ) - (aux_sym_10891 B₁ : ℝ) / 96 * auxDef_2503 μ =
      (h * T - μ * ((aux_sym_10891 B₁ : ℝ) / 96 * auxDef_2503 μ)) / μ := by
    field_simp
  rw [aux_sym_6595, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right h_step_2030 hμ.le

theorem finset_sum_le_lem_50 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : aux_sym_10891 B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |logDef_8 B₁ / A * ∑ a ∈ Finset.Icc 1 A, (aux_sym_217 B₁ (auxDef_1323 B₁ A a) μ : ℝ) -
        aux_sym_10891 B₁ / 96 * auxDef_2503 μ| ≤ 7 * logDef_8 B₁ + 1 := by
  have h_step_26068 := aux_le_lem_7556 hB₁
  have h_step_25218 : (aux_sym_10891 B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have h_step_37854 : 0 < A := by exact_mod_cast hA'
  have h_step_54887 := aux_lt_lem_914 hB₁
  have key := finset_sum_le_lem_26 hB₁ h_step_37854 hμ
  have h_step_12338 : ∀ a ∈ Finset.Icc 1 A,
      depth (aux_sym_10891 B₁) (auxDef_1323 B₁ A a) μ / μ ≤ aux_sym_217 B₁ (auxDef_1323 B₁ A a) μ ∧
        (aux_sym_217 B₁ (auxDef_1323 B₁ A a) μ : ℝ) ≤ depth (aux_sym_10891 B₁) (auxDef_1323 B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ auxDef_1323 B₁ A a := by unfold auxDef_1323; positivity
    have h1 := aux_le_lem_2570 hB₁ hc hμ
    have h2 := aux_le_lem_824 hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set aux_sym_7644 := ∑ a ∈ Finset.Icc 1 A, depth (aux_sym_10891 B₁) (auxDef_1323 B₁ A a) μ / μ with h_step_13365
  set L := ∑ a ∈ Finset.Icc 1 A, (aux_sym_217 B₁ (auxDef_1323 B₁ A a) μ : ℝ) with hL
  have hs1 : aux_sym_7644 ≤ L := Finset.sum_le_sum fun a ha => (h_step_12338 a ha).1
  have aux_sym_4074 : L ≤ aux_sym_7644 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (h_step_12338 a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := logDef_8 B₁ with h_step_54041
  have hc1 : Ω / A * aux_sym_7644 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have aux_sym_514 : Ω / A * L ≤ Ω / A * aux_sym_7644 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left aux_sym_4074 (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (aux_sym_7644 + A * 6) = Ω / A * aux_sym_7644 + 6 * Ω := by field_simp
    linarith
  have h_step_50422 : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have h_step_30143 : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have h_step_25953 : (aux_sym_10891 B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (aux_sym_10891 B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (aux_sym_10891 B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end aux_sym_9833.AuxNs38
