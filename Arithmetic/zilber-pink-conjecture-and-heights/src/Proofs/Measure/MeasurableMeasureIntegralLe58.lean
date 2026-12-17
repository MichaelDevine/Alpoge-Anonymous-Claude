module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberField319
public import Proofs.Measure.MeasureGaloisNumberFieldLe401
public import Proofs.Measure.MeasurableMeasureIntegral113

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private theorem aux_le_lem_6750 {aux_sym_899 : ℝ} (hL : 0 ≤ aux_sym_899) : (auxDef_243 aux_sym_899 : ℝ) ≤ 4 * aux_sym_899 + 1 := by
  unfold auxDef_243
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * aux_sym_899 by linarith)
  linarith

private theorem aux_le_lem_10402 {aux_sym_899 : ℝ} : 4 * aux_sym_899 ≤ auxDef_243 aux_sym_899 := Nat.le_ceil _

private theorem aux_le_lem_3665 {aux_sym_899 : ℝ} (hL : 100 ≤ aux_sym_899) : 3 ≤ auxDef_8779 aux_sym_899 := by
  unfold auxDef_8779 auxDef_243
  have : 1 ≤ ⌈4 * aux_sym_899⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem aux_le_lem_1070 {aux_sym_899 : ℝ} (hL : 100 ≤ aux_sym_899) : (auxDef_8779 aux_sym_899 : ℝ) ≤ aux_sym_899 ^ 2 := by
  unfold auxDef_8779
  push_cast
  have := aux_le_lem_6750 (show 0 ≤ aux_sym_899 by linarith)
  nlinarith

private theorem aux_le_lem_4946 {aux_sym_899 : ℝ} (hL : 100 ≤ aux_sym_899) {c₀ aux_sym_10316 : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * aux_sym_899 + 1) :
    aux_sym_899 ^ c₀ + (2 * N + 1) * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316) ≤ aux_sym_899 ^ (max c₀ aux_sym_10316 + 5) ∧
      aux_sym_899 ^ c₀ + (12 * N + 2) ≤ aux_sym_899 ^ (max c₀ aux_sym_10316 + 5) := by
  have aux_sym_9303 : (1 : ℝ) ≤ aux_sym_899 := by linarith
  set M := max c₀ aux_sym_10316
  set A := aux_sym_899 ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ aux_sym_9303
  have h_step_32148 : aux_sym_899 ≤ A := by
    calc aux_sym_899 = aux_sym_899 ^ 1 := (pow_one aux_sym_899).symm
      _ ≤ A := pow_le_pow_right₀ aux_sym_9303 (by omega)
  have h_step_39751 : aux_sym_899 ^ 2 ≤ A := pow_le_pow_right₀ aux_sym_9303 (by omega)
  have h_step_19649 : aux_sym_899 ^ c₀ ≤ A := pow_le_pow_right₀ aux_sym_9303 (by omega)
  have h_step_12982 : aux_sym_899 ^ aux_sym_10316 ≤ A := pow_le_pow_right₀ aux_sym_9303 (by omega)
  have h_step_17027 : aux_sym_899 * aux_sym_899 ^ aux_sym_10316 ≤ A := by
    calc aux_sym_899 * aux_sym_899 ^ aux_sym_10316 = aux_sym_899 ^ (aux_sym_10316 + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ aux_sym_9303 (by omega)
  have aux_sym_7299 : (10 : ℝ) ^ 6 ≤ aux_sym_899 ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ aux_sym_899 ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : aux_sym_899 ^ (M + 5) = A * aux_sym_899 ^ 3 := by rw [hA, ← pow_add]
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_12026 : (0 : ℝ) ≤ aux_sym_899 ^ aux_sym_10316 := by positivity
  have h_step_42392 : (0 : ℝ) ≤ 360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316 := by positivity
  have h1 : (2 * N + 1) * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316) ≤ (8 * aux_sym_899 + 3) * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_42392
  have h_step_8716 : 4000 * A ≤ A * aux_sym_899 ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem measurable_integral_ne_zero_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 100 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    aux_sym_899 ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * aux_sym_899 →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * aux_sym_899 ^ c₀) (aux_sym_899 ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.AuxNs2627 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => nnrealDef_204 aux_sym_899 e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (nnrealDef_204 aux_sym_899 e₀ x : ℝ)) * Real.log q + l * aux_sym_899 ^ c) (aux_sym_899 ^ c / S) := by
  obtain ⟨aux_sym_10316, hD⟩ := AuxNs423.integral_log_le_lem_2 L
  refine ⟨max c₀ aux_sym_10316 + 5, ?_⟩
  intro w ω β S G aux_sym_899 l b _ e₀ hreg aux_sym_10160 hL h_step_8232 h_step_660 hLc hl h_step_40934 h_step_26212 hem he1 hex aux_sym_2136 h_step_12549 hbL hbase q _ h_step_34073 hbq hq
  set c := max c₀ aux_sym_10316 + 5 with hc
  have aux_sym_9303 : (1 : ℝ) ≤ aux_sym_899 := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have aux_sym_2784 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_49786 : aux_sym_899 ≤ aux_sym_899 ^ c := le_self_pow₀ aux_sym_9303 (by omega)
  have h_step_30251 : aux_sym_899 ^ aux_sym_10316 ≤ S := le_trans (pow_le_pow_right₀ aux_sym_9303 (by omega)) (hLc.trans aux_sym_2784)
  have h_step_43974 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [h_step_660 P hP]
  have hs : AuxNs423.AuxNs1802 w ω S G aux_sym_899 l b aux_sym_10316 (auxDef_8779 aux_sym_899) :=
    { reg := hreg, fld_121 := aux_sym_10160, aux_sym_5953 := aux_le_lem_3665 hL, aux_sym_2597 := aux_le_lem_1070 hL, fld_1220 := hL, aux_sym_2153 := h_step_8232,
      log_fld_16 := h_step_660, fld_2427 := h_step_30251, aux_sym_5359 := hl, aux_sym_6553 := h_step_40934, aux_sym_8911 := h_step_26212, fld_1258 := h_step_12549, bL := hbL, step := hD,
      shrink := AuxNs423.of_log_lem_14 hreg h_step_43974 }
  clear hD
  have he₀ : AuxNs423.AuxNs3714 l e₀ := ⟨hem, he1, hex, aux_sym_2136⟩
  have h_step_17229 := hs.aux_lt_lem_368
  have h_step_3466 := hs.log_le_lem_781
  have h_step_30172 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : AuxNs423.AuxNs262 w ω S l e₀ β (b ^ 6) (l * aux_sym_899 ^ c₀) (aux_sym_899 ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [AuxNs423.le_of_nnreal_lem_103 h_step_17229.le e₀, Real.log_nonneg h_step_30172], le_rfl⟩
  set N := auxDef_243 aux_sym_899 with h_step_50861
  have h_step_10567 : (N : ℝ) ≤ 4 * aux_sym_899 + 1 := aux_le_lem_6750 (by linarith)
  have aux_sym_9796 : 4 * aux_sym_899 ≤ N := aux_le_lem_10402
  have aux_sym_4785 : S ^ (1 / 4 : ℝ) ≤ Real.exp (aux_sym_899 / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_step_16116 : Real.exp (aux_sym_899 / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have h_step_42945 : (0 : ℝ) < 2 ^ N := by positivity
  have h_step_48168 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨aux_sym_8159, h_step_13198⟩ := aux_le_lem_4946 hL (c₀ := c₀) (aux_sym_10316 := aux_sym_10316) h_step_10567
  have h_step_10172 : 180 * aux_sym_899 ≤ aux_sym_899 ^ c := by
    have h_step_16821 : aux_sym_899 ^ 3 ≤ aux_sym_899 ^ c := pow_le_pow_right₀ aux_sym_9303 (by omega)
    have h2 : 180 ≤ aux_sym_899 * aux_sym_899 := by nlinarith
    have : 180 * aux_sym_899 ≤ aux_sym_899 ^ 3 := by
      calc 180 * aux_sym_899 ≤ (aux_sym_899 * aux_sym_899) * aux_sym_899 := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = aux_sym_899 ^ 3 := by ring
    linarith
  have h_step_7659 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316) := rfl
  have h_step_42629 : 2 * l * S ^ (1 / 4 : ℝ) + (l * aux_sym_899 ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * aux_sym_899 ^ c₀ + (2 * N + 1) * (l * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316)) =
        l * (aux_sym_899 ^ c₀ + (2 * N + 1) * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316)) := by ring
    rw [this]
    have h_step_15981 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have h_step_27146 : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have h_step_32201 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_step_15981 3
      have aux_sym_755 : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← aux_sym_755, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_8159 h_step_17229.le, mul_le_mul_of_nonneg_left hLc h_step_17229.le]
  have h_step_6520 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have h_step_47916 : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_step_42058 : aux_sym_899 ^ c₀ / S + (12 * N + 2) / S ≤ aux_sym_899 ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h_step_13198 hS0.le
  have h_step_8288 : aux_sym_899 ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine h_step_42058.trans ?_
    rw [div_le_iff₀ hS0, h_step_6520]
    exact hLc.trans h_step_47916
  have aux_sym_4735 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, h_step_1806⟩ := hs.aux_sym_338 he₀ h0 q hbq hq h_step_48168 h_step_7659 aux_sym_2784 h_step_42629 h_step_8288 aux_sym_4735
  refine AuxNs423.of_nnreal_lem_234 w hH ?_ (h_step_1806.trans h_step_42058)
  rw [hU] at hB
  unfold AuxNs423.integralNnrealDef at hB
  have : l * aux_sym_899 ^ c₀ + (2 * N + 1) * (l * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316)) ≤ l * aux_sym_899 ^ c := by
    have e1 : l * aux_sym_899 ^ c₀ + (2 * N + 1) * (l * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316)) =
        l * (aux_sym_899 ^ c₀ + (2 * N + 1) * (360 * aux_sym_899 + 2 + aux_sym_899 ^ aux_sym_10316)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left aux_sym_8159 h_step_17229.le
  have e2 : l * (∫ x, (nnrealDef_204 aux_sym_899 e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((nnreal_aux_2 (auxDef_8779 aux_sym_899))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end aux_sym_9833.Field.AuxNs305
