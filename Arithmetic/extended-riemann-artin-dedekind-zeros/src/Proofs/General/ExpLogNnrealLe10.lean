module
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Finset.FinsetLe13

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs4769.ExpLogNs13

open aux_sym_9833

theorem aux_le_lem_7848 {c₀ : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h_step_5876 : AuxNs1240 c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.aux_sym_1729.le aux_sym_4786.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.aux_sym_2272
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.aux_sym_5686]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (h_step_5876.1.2.trans (sc.fld_2523.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.fld_2271 (by positivity)).1 hinv

theorem aux_lem_13900 {c₀ c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hcc : c' ≤ c) (h_step_5876 : AuxNs1240 c₀ sc g)
    (hT : aux_sym_7357.auxDef_12108 sc) (hW : aux_sym_4585 c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    aux_sym_4585 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) (aux_le_lem_7848 h_step_5876)
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : 1 ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  exact ⟨aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957.aux_lem_15531 hcc hW, (pow_le_pow_right₀ h_step_45884 hcc).trans hG,
    (pow_le_pow_right₀ aux_sym_4939 hcc).trans hΛ⟩

theorem le_of_exp_nnreal_lem_3 {c₀ : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h_step_5876 : AuxNs1240 c₀ sc g) (hT : aux_sym_7357.auxDef_12108 sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (h_step_50127 : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := aux_le_lem_7848 h_step_5876
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4200 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have h_step_41509 : 0 < sc.G := by linarith [sc.aux_sym_10381]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.fld_2271.le aux_sym_4200
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans h_step_50127).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem exp_le_lem_118 {c₀ : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (h_step_5876 : AuxNs1240 c₀ sc g) (hT : aux_sym_7357.auxDef_12108 sc) {Θ : ℝ}
    (h_step_45884 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) (aux_le_lem_7848 h_step_5876)
  have hpos : 0 < g.β * sc.T := mul_pos g.fld_2271 (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 h_step_45884
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
  linarith

end aux_sym_10207.aux_sym_142.AuxNs4769.ExpLogNs13

end
