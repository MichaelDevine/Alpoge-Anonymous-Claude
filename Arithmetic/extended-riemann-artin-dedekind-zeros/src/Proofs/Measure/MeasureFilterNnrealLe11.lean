module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.ZMod.ZmodNnreal9

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_sym_6649.mono {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h : aux_sym_6649 c sc g) (hc : c' ≤ c) : aux_sym_6649 c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.aux_sym_7415.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.aux_sym_10381
  exact ⟨AuxNs1240.mono hc h.aux_sym_7415, le_trans (pow_le_pow_right₀ h_step_45884 hc) h.aux_sym_7269,
    le_trans (pow_le_pow_right₀ hG hc) h.fld_1990, h.aux_sym_4140⟩

theorem aux_le_lem_1255 {C C' c c' r : ℕ} {ε : ℝ} (sc : AuxStruct286) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_27643 : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 h_step_27643 r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans h_step_27643) r)

theorem le_of_nnreal_lem_144 (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem aux_le_lem_10080 (sc : AuxStruct286) {aux_sym_2776 : ℝ} (hR : 0 ≤ aux_sym_2776) {a b : ℕ} (hab : a ≤ b) :
    aux_sym_2776 * sc.T ^ a ≤ aux_sym_2776 * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.aux_sym_5686]) hab) hR

theorem AuxNs6858.mono {C c C' c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl aux_sym_2565 : ℕ} (h : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hC : C' ≤ C) (hc : c' ≤ c) :
    AuxNs6858 C' c' sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.aux_sym_1209]
  refine { h with aux_sym_7420 := ?_, fld_748 := ?_, aux_sym_3267 := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.aux_sym_7420
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.fld_748
  · exact le_trans (aux_le_lem_1255 sc h.ε_pos hC hc) h.aux_sym_3267

theorem aux_sym_4207 (sc : AuxStruct286) (k : ℕ) : 0 ≤ aux_sym_7357.aux_decl_302 sc k :=
  Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _

theorem aux_le_lem_9782 (sc : AuxStruct286) (k : ℕ) : aux_sym_7357.aux_decl_302 sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.aux_sym_5686]) (by linarith)

theorem aux_le_lem_3757 (sc : AuxStruct286) (k : ℕ) : aux_sym_7357.aux_decl_302 sc k ≤ aux_sym_7357.aux_decl_302 sc (k + 1) := by
  unfold aux_sym_7357.aux_decl_302
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.aux_sym_5686])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : aux_sym_9833.AuxNs1686} in
theorem Le.aux_sym_224 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_step_34477 => (h.2 A X h_step_34477).trans hδ⟩

theorem aux_sym_6649.aux_le_lem_4673 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h : aux_sym_6649 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.aux_sym_7415.2.2.2.1) hT

theorem AuxNs3837.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : AuxNs3837 K Q) (hK : K' ≤ K) :
    AuxNs3837 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem aux_le_lem_4027 (sc : AuxStruct286) {aux_sym_2776 q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_2776 * sc.T ^ b ≤ q) : aux_sym_2776 * sc.T ^ a ≤ q := by
  rcases le_total 0 aux_sym_2776 with hR | hR
  · exact le_trans (aux_le_lem_10080 sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.aux_sym_5686]) a
    nlinarith

end aux_sym_10207.Filter
