import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

theorem aux_lem_22320 : auxDef_12169 := by
  intro h_step_49001 h_step_28269 h_step_21929 h_step_43229 h_step_28517 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.aux_le_lem_9047
  have h_step_15434 := hK.aux_le_lem_2325
  have h_step_35349 : 0 ≤ K.S.aux_sym_79 := Real.sqrt_nonneg _
  have h_step_9945 := hK.aux_le_lem_3550
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.aux_le_lem_2126 (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.aux_le_lem_73 59
    push_cast at h₁
    linarith
  have h_step_4520 : (c : ℝ) * K.μ + c' * K.μ + K.S.aux_sym_5341 < K.S.card := by
    refine hK.card_lt_lem_9 ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.aux_sym_5341 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_step_42354 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num))
  have aux_sym_8976 := (h_step_28517 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_step_42354)
  have h_step_7295 := (h_step_28517 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_step_42354)
  have hπ := hK.aux_sym_10912.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.aux_sym_8586 Z w d x f j m →
      K.S.AuxNs5071 Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_step_49001 K.S).mono hx.2 le_rfl fun P hP hR => (h_step_21929 K.S P Z w d x f _ hP hR).aux_sym_3679 x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_step_43229 K.S Z w a b y y' e e' _ _ _ hF aux_sym_8976 h_step_7295 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') h_step_4520
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_step_28269 K.S a b).2.2⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
