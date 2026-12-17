module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDetDistNeZero2
public import Proofs.Measure.MeasureZmodNnreal14
public import Proofs.Measure.MeasureDistLogNeZero7
public import Proofs.Measure.MeasureLogNnrealEqZero
public import Proofs.Measure.MeasureDistNnrealLe4
public import Proofs.Measure.MeasureIntegrableIntegralLe56
public import Proofs.Measure.MeasureMatrixDetEq17
public import Proofs.Measure.MeasureMatrixDetNeZero3
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

private theorem of_nnreal_lem_198 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (hT : (100 : ℝ) ≤ sc.T)
    (h_step_45884 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_43816 σ : Type} [Fintype σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : AuxNs5511 c' sc g e st m l L q₀ N Q H) :
    AuxNs5511 c sc g e st m l L q₀ N Q H := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_54648 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_45884 hcc
  refine { h with aux_sym_3267 := fun α => ?_, fld_374 := fun α => ?_, fld_981 := fun α => ?_, fld_2502 := fun π => ?_ }
  · have h1 := h.aux_sym_3267 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.fld_374 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.fld_981 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.fld_2502 π
    have hH : 0 ≤ H := le_trans zero_le_one h.aux_sym_6723
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem aux_lem_14300 {c : ℕ} (hc : 1 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_step_45884 : Real.log (g.β * sc.T) ≤ Θ) (h_step_55190 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    linarith
  have h_step_17974 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_step_49552, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.aux_le_lem_5434
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_561
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have aux_sym_4939 : (1 : ℝ) ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha aux_sym_4939) aux_sym_9572
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem aux_le_lem_1451 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem aux_le_lem_1503 {k σ S Dg aux_sym_1319 ny h_step_52082 T h_step_1710 h_step_39110 Φ h_step_9304 M aux_sym_9065 hi ϖ h_step_12501 h_step_15570 : ℝ}
    (aux_sym_6640 : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (aux_sym_9572 : 1 ≤ T) (hM : 1 ≤ M) (h_step_51541 : 0 ≤ h_step_15570) (h_step_13124 : h_step_15570 ≤ M) (h_step_25247 : σ ≤ h_step_12501)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (aux_sym_10160 : 0 ≤ aux_sym_9065) (h_step_42797 : 0 ≤ h_step_1710) (h_step_21463 : 0 ≤ h_step_39110) (h_step_8675 : h_step_1710 ≤ Φ) (h_step_4596 : h_step_39110 ≤ Φ)
    (h_step_7447 : 1 ≤ Φ) (h_step_7858 : (14 * aux_sym_9065 + 4) * Φ ≤ h_step_9304)
    (aux_sym_10764 : aux_sym_1319 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (aux_sym_8976 : k * σ * S - Dg - (aux_sym_9065 * h_step_1710 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_step_15570) + k * σ * T⁻¹) ≤ h_step_52082) :
    aux_sym_1319 + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_step_52082 ≤
      h_step_9304 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T) := by
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_41279 : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg aux_sym_6142 h_step_41279
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_6692 : 0 ≤ Φ := le_trans h_step_42797 h_step_8675
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have h_step_11319 : 0 ≤ h_step_12501 := le_trans h_step_41279 h_step_25247
  have h_step_49465 : 0 ≤ M * k ^ 2 * h_step_12501 := by positivity
  have h_step_11590 : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have h_step_4202 : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = aux_sym_9065 * h_step_1710 * (M * (hi * ϖ + k) + (k + 1) * 2 * h_step_15570) := ⟨_, rfl⟩
  obtain ⟨aux_sym_2639, aux_sym_3652⟩ : ∃ aux_sym_2639, aux_sym_2639 = aux_sym_9065 * h_step_1710 * ((k + 1) * (σ / T ^ 2) * h_step_15570) := ⟨_, rfl⟩
  have hsplit : aux_sym_9065 * h_step_1710 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_step_15570) = E + aux_sym_2639 := by rw [hE, aux_sym_3652]; ring
  rw [hsplit] at aux_sym_8976
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + aux_sym_2639 + k * σ * T⁻¹)) ≤ 2 * (k * σ) * h_step_52082 :=
    mul_le_mul_of_nonneg_left aux_sym_8976 (by positivity)
  have h_step_21217 : 2 * (k * σ) * (k * σ * S - Dg - (E + aux_sym_2639 + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * aux_sym_2639 - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← h_step_4202]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have aux_sym_6981 : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : aux_sym_1319 + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_step_52082 ≤
      h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * aux_sym_2639 := by
    linarith
  have h2b : 2 * (k * σ) * aux_sym_2639 ≤ 4 * aux_sym_9065 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have h_step_47183 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg h_step_41279 hT.le) h_step_47183
    have f1 : (k + 1) * (σ / T ^ 2) * h_step_15570 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) h_step_13124 h_step_51541 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have aux_sym_2616 : 2 * (k * σ) * aux_sym_2639 ≤ 2 * aux_sym_9065 * h_step_1710 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * aux_sym_2639 = 2 * aux_sym_9065 * h_step_1710 * (k * σ * ((k + 1) * (σ / T ^ 2) * h_step_15570)) := by rw [aux_sym_3652]; ring
        _ ≤ 2 * aux_sym_9065 * h_step_1710 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * aux_sym_9065 * h_step_1710 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have aux_sym_9157 := mul_le_mul_of_nonneg_left h_step_8675 (by positivity : (0 : ℝ) ≤ 4 * aux_sym_9065 * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * aux_sym_2639 ≤ 2 * aux_sym_9065 * h_step_1710 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := aux_sym_2616
      _ = (4 * aux_sym_9065 * M * (k ^ 2 * σ ^ 2 / T)) * h_step_1710 := by ring
      _ ≤ (4 * aux_sym_9065 * M * (k ^ 2 * σ ^ 2 / T)) * Φ := aux_sym_9157
      _ = 4 * aux_sym_9065 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * aux_sym_9065 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_step_12501) := by
    have u1 : (k + 1) * 2 * h_step_15570 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * h_step_15570 ≤ (2 * k) * 2 * h_step_15570 :=
        mul_le_mul_of_nonneg_right (by linarith) h_step_51541
      have a2 : 4 * k * h_step_15570 ≤ 4 * k * M := mul_le_mul_of_nonneg_left h_step_13124 (by linarith)
      linarith
    have aux_sym_8753 : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_step_15570) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_step_12501) := by
      have v1 : k * σ * ((k + 1) * 2 * h_step_15570) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * h_step_12501) := by
        have aux_sym_3055 : k ^ 2 * σ ≤ k ^ 2 * h_step_12501 := mul_le_mul_of_nonneg_left h_step_25247 (sq_nonneg k)
        have aux_sym_2416 : k ^ 2 * h_step_12501 ≤ M * (k ^ 2 * h_step_12501) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans aux_sym_3055 aux_sym_2416
        have := mul_le_mul_of_nonneg_left this aux_sym_7333
        linarith [show M * (M * (k ^ 2 * h_step_12501)) = M * (M * k ^ 2 * h_step_12501) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_step_15570) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * h_step_15570) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have aux_sym_10939 : 2 * (k * σ) * E = 2 * aux_sym_9065 * h_step_1710 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_step_15570)) := by
      rw [hE]; ring
    have u4 : 2 * aux_sym_9065 * h_step_1710 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_step_15570)) ≤
        2 * aux_sym_9065 * h_step_1710 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_step_12501)) :=
      mul_le_mul_of_nonneg_left aux_sym_8753 (by positivity)
    have h_step_45198 : 2 * aux_sym_9065 * h_step_1710 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_step_12501)) ≤
        2 * aux_sym_9065 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_step_12501)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h_step_8675 (by positivity)
    have h_step_16111 : 2 * aux_sym_9065 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_step_12501)) ≤
        10 * aux_sym_9065 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_step_12501) := by
      have : 0 ≤ aux_sym_9065 * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : h_step_39110 * M ≤ Φ * M := mul_le_mul_of_nonneg_right h_step_4596 aux_sym_7333
    calc h_step_39110 * M * (hi ^ 2 + M * k ^ 2 * h_step_12501 + k ^ 2 * σ ^ 2 / T) ≤ h_step_39110 * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have h_step_15933 : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le h_step_7447 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 h_step_15933
    linarith
  have h5 : 10 * aux_sym_9065 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_step_12501) ≤ 10 * aux_sym_9065 * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * h_step_12501 ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have aux_sym_10106 := mul_le_mul_of_nonneg_right h_step_7858 (mul_nonneg aux_sym_7333 hB0)
  have aux_sym_8197 : h_step_9304 * M * B = h_step_9304 * (M * B) := by ring
  rw [aux_sym_8197]
  have h_step_35621 : 4 * aux_sym_9065 * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * aux_sym_9065 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, h_step_35621, aux_sym_10106]

set_option maxHeartbeats 800000 in
theorem exact (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, aux_sym_83 ℓ D.aux_sym_228 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨aux_sym_6769, hC⟩ := dist_nnreal_le_lem_18 hS 1
  obtain ⟨aux_sym_9065, hL⟩ := dist_log_ne_zero_lem hS 1
  obtain ⟨aux_sym_6792, hP⟩ := dist_log_ne_zero_lem_7 hS 1
  obtain ⟨aux_sym_2016, hI⟩ := dist_log_ne_zero_lem_3 hS 1
  obtain ⟨cF, hF⟩ := AuxNs3147.dist_log_ne_zero_lem_4 hS
  obtain ⟨h_step_42461, hO⟩ := AuxNs3147.aux_sym_3699 hS
  refine ⟨aux_sym_6769 + aux_sym_9065 + aux_sym_6792 + aux_sym_2016 + cF + h_step_42461 + 100 * (aux_sym_9065 + aux_sym_6792 + aux_sym_2016 + 1) + 10, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179
    lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ h_step_55190 hH h_step_45884 J k ν hν aux_sym_9068 h_step_33949 h_step_11153 h_step_53001 σ' hσ1 h_step_41347 h_step_13805 hΛ Z aux_sym_5944 D h_step_5815 h_step_3064 hDz => ?_⟩
  have aux_sym_9897 := aux_lem_14300 (by omega) hR hσ1 h_step_45884 h_step_55190 hΛ
  obtain ⟨h_step_49552, h_step_17974, h_step_33655, h_step_8675, hn, h_step_16735⟩ := aux_sym_9897
  have h_step_11944 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_step_17974 hc') hG
  have h_step_4456 : ∀ c' : ℕ, c' ≤ c → AuxNs5511 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    of_nnreal_lem_198 hc' h_step_49552 h_step_17974 h_step_33655 h_step_10179
  have h_step_51115 : ∀ c' : ℕ, c' ≤ c → AuxNs1240 c' sc g := fun c' hc' => AuxNs1240.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) aux_sym_9068)
  have h_step_45949 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_step_14561 (by norm_num)
  have h_step_54627 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_step_14561 h_step_41347)
  have h_step_5248 : 0 ≤ hi := le_trans h_step_54627.le hlh
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_7447 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have h_step_17736 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_16123 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_41210 : ((100 * (aux_sym_9065 + aux_sym_6792 + aux_sym_2016 + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    aux_le_lem_1451 (by omega) h_step_8675
  have h_step_13124 : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_step_28445 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 ≤ nnrealSumDef_5 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC aux_sym_6769 le_rfl w sc g (h_step_51115 aux_sym_6769 (by omega)) (h_step_11944 aux_sym_6769 (by omega)) e st m l L q₀ N Q H
      (h_step_4456 aux_sym_6769 (by omega)) J u hu).2.1 Z aux_sym_5944
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H h_step_10179 lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ h_step_55190 hH h_step_45884
      J ν hν aux_sym_9068 h_step_33949 h_step_11153 h_step_53001 σ' hσ1 h_step_41347 h_step_13805 hΛ Z aux_sym_5944 D h_step_5815 h_step_3064 hDz
  · intro s hs h_step_6090
    have aux_sym_8976 := hL aux_sym_9065 le_rfl w sc g (h_step_51115 aux_sym_9065 (by omega)) (h_step_11944 aux_sym_9065 (by omega)) e st m l L q₀ N Q H (h_step_4456 aux_sym_9065 (by omega))
      lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ J ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_13805 (h_step_16735 aux_sym_9065 (by omega)) Z aux_sym_5944 (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs h_step_6090 D h_step_5815 hDz
    rw [pow_one] at aux_sym_8976
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have aux_sym_10764 := hF cF le_rfl w sc g (h_step_51115 cF (by omega)) (h_step_11944 cF (by omega)) e st m l L q₀ N Q H
      (h_step_4456 cF (by omega)) lo hi hsupp h_step_53483 hlh Θ hm hQ h_step_55190 h_step_45884 J ν hν aux_sym_9068 h_step_33949 h_step_11153 (fun u => (h_step_53001 u).1) σ' hσ1 h_step_41347
      h_step_13805 (h_step_16735 cF (by omega)) Z aux_sym_5944 D h_step_5815 h_step_3064 hDz _ hp
    have hcs := h_step_28445 s hs
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.eq_of_nnreal_lem_359]
    push_cast
    have hK : (14 * (aux_sym_9065 : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ h_step_41210
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ aux_sym_6792 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ aux_sym_2016 := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (aux_le_lem_1503 aux_sym_6640 h_step_14561 (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) h_step_13124 h_step_45949 h_step_5248 (Real.sqrt_nonneg _)
      (Nat.cast_nonneg aux_sym_9065) (by positivity) (by positivity) h_step_17736 h_step_16123 h_step_7447 hK aux_sym_10764 hcs aux_sym_8976)
    ring

end aux_sym_10207.AuxNs124
