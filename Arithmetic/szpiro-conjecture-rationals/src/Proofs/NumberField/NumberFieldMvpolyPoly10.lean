import Proofs.WittVector.WittNumberFieldPlace4

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial

def auxDef_7748 (cm aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + aux_sym_8218 a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_9421 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem le_of_mvpoly_lem_101 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ mvpolyCoeffSumDef P :=
  Finset.sum_nonneg fun _ _ => aux_le_lem_9421 _

private theorem aux_le_lem_2465 (G : (AuxStruct153 F)[X]) : 0 ≤ coeffSumDef G :=
  Finset.sum_nonneg fun _ _ => le_of_mvpoly_lem_101 _

private theorem log_le_of_number_field_lem_35 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem log_le_lem_681 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) :
    1 + Real.log |(discr F : ℝ)| ≤ numberFieldLogDef_18 G α β lam := by
  unfold numberFieldLogDef_18
  linarith [aux_le_lem_2465 G, aux_le_lem_9421 α, aux_le_lem_9421 β, le_of_mvpoly_lem_101 lam]

end

theorem aux_lem_22356 {cm aux_sym_8218 : ℕ → ℕ → ℕ → ℕ} (hm : numberFieldPlaceMvpolyDef_15 cm) (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) :
    AuxNs3742 (auxDef_7748 cm aux_sym_8218) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have h_step_54353 := log_le_lem_681 G α β lam
  have hL := log_le_of_number_field_lem_35 F
  have aux_sym_1538 : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨aux_sym_1538, by linarith, h_step_54353, ?_⟩
  have aux_sym_7610 : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have h_step_9736 : (0 : ℝ) ≤ aux_sym_8218 a N d := Nat.cast_nonneg _
  have hc1 : ((auxDef_7748 cm aux_sym_8218 a N d : ℕ) : ℝ) = cm a N d + aux_sym_8218 a N d * (cm a N d + 1) := by
    unfold auxDef_7748
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with h_step_41736 |
    ⟨aux_sym_5294, α₁, β₁, h_step_20242, s', t', h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_3145, h1t, aux_sym_5102, hlo, aux_sym_10764, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg h_step_9736 (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ numberFieldLogDef_18 G α β lam)]
  right
  generalize numberFieldLogDef_18 G α β lam = aux_sym_1849 at *
  have h_step_24650 : 0 ≤ aux_sym_1849 := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * aux_sym_1849 := mul_nonneg aux_sym_7610 h_step_24650
  obtain ⟨m0, z, h_step_40165, hm0, hz, h_step_50089, h_step_46294, h_step_16760, h_step_18726, hxz⟩ :=
    hq a N d F hd aux_sym_5294 s' t' _ hΛ hD.a1 hD.N2 h_step_41516 aux_sym_4071 aux_sym_3145 h1t aux_sym_5102 hw
  have hK : ((auxDef_7748 cm aux_sym_8218 a N d : ℕ) : ℝ) * aux_sym_1849 = cm a N d * aux_sym_1849 + aux_sym_8218 a N d * (cm a N d + 1) * aux_sym_1849 := by
    rw [hc1]
    ring
  have hQ : (aux_sym_8218 a N d : ℝ) * (1 + cm a N d * aux_sym_1849 + Real.log |(discr F : ℝ)|) ≤ aux_sym_8218 a N d * (cm a N d + 1) * aux_sym_1849 := by
    have h : 1 + cm a N d * aux_sym_1849 + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * aux_sym_1849 := by linarith
    calc (aux_sym_8218 a N d : ℝ) * (1 + cm a N d * aux_sym_1849 + Real.log |(discr F : ℝ)|) ≤ aux_sym_8218 a N d * ((cm a N d + 1) * aux_sym_1849) :=
          mul_le_mul_of_nonneg_left h h_step_9736
      _ = aux_sym_8218 a N d * (cm a N d + 1) * aux_sym_1849 := by ring
  have h_step_17208 : 0 ≤ (aux_sym_8218 a N d : ℝ) * (cm a N d + 1) * aux_sym_1849 := mul_nonneg (mul_nonneg h_step_9736 (by linarith)) h_step_24650
  have h_step_20316 : (cm a N d : ℝ) * aux_sym_1849 ≤ ((auxDef_7748 cm aux_sym_8218 a N d : ℕ) : ℝ) * aux_sym_1849 := by linarith
  have h_step_21179 : (aux_sym_8218 a N d : ℝ) * (1 + cm a N d * aux_sym_1849 + Real.log |(discr F : ℝ)|) ≤
      ((auxDef_7748 cm aux_sym_8218 a N d : ℕ) : ℝ) * aux_sym_1849 := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, fun i m => (aux_sym_4071 i m).trans h_step_20316, h_step_45747.trans h_step_20316, h_step_38914.trans h_step_20316,
    fun m => (aux_sym_446 m).trans h_step_20316, hm0.trans h_step_21179, fun i => ⟨(h_step_40165 i).1, fun m => ((h_step_40165 i).2.1 m).trans h_step_21179, (h_step_40165 i).2.2⟩,
    fun l => ?_, ?_, ?_, h_step_16760, h_step_18726, aux_sym_3145, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ aux_sym_6653) h_step_50089
    linarith
  · refine h_step_46294.trans (mul_le_mul_of_nonneg_left ?_ aux_sym_6653)
    linarith

end aux_sym_5167.D
