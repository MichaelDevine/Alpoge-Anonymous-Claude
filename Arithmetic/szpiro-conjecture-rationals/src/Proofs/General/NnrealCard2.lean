import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem aux_lem_22320 : auxDef_12169 := by
  intro aux_sym_8572 h_step_28517 A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_9608, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_30612, hNM, -, -, h_step_7875, -, -⟩ :=
    aux_sym_8572.rep
  have hL := h_step_28517 K hK
  have hπ := hK.aux_sym_10912.1
  have hμ := hK.aux_le_lem_9047
  have h_step_15434 := hK.aux_sym_5341.2.1
  have h_step_9535 := hK.aux_sym_5341.1
  have h_step_12072 : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have h_step_8768 : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have h_step_35349 : 0 ≤ K.S.aux_sym_79 := Real.sqrt_nonneg _
  have h_step_9945 := hK.aux_le_lem_3550
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.aux_le_lem_2126 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.aux_le_lem_73 59
    push_cast at h₁
    linarith
  have h_step_4520 : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.aux_sym_5341 < K.S.W.card := by
    refine hK.card_lt_lem_9 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.aux_sym_5341 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_step_34317 : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_step_4520
    linarith
  have h_step_24380 : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ h_step_4520
    linarith
  have h_step_8187 : 1 ≤ K.Q := le_trans (by norm_num) hK.fld_374
  have h_step_42612 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ h_step_8187 (by norm_num)))
  have h_step_39274 : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ h_step_8187 (by norm_num)))
  have aux_sym_8976 := hL.low c y hy.1 h_step_42612
  have h_step_7295 := hL.low c' y' hy'.1 h_step_39274
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : AuxNs5071 K.S Z a y e (10 * K.π) (c * K.μ) :=
    h_step_9608 K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : AuxNs5071 K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    h_step_9608 K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := h_step_30612 K.S Z a b y y' e e' _ _ _ _ r r' aux_sym_8976 h_step_7295 hF h_step_4520
  have hN := hNM K.S Z a y e _ _ _ r hF h_step_34317
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF h_step_24380
  have hI := h_step_7875 K.S Z a b y y' e e' _ _ _ _ r r' aux_sym_8976 h_step_7295 hF h_step_4520
  have aux_sym_7719 : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : aux_sym_2804 y ≤ aux_sym_1573 K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * aux_sym_2804 y ≤ e' * (aux_sym_1573 K.S a 0 + e) := mul_le_mul_of_nonneg_left hny aux_sym_7719
    have h₂ : K.S.aux_sym_79 ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [aux_sym_1573, aux_decl_973]

end aux_sym_5167.E.AuxStruct286
