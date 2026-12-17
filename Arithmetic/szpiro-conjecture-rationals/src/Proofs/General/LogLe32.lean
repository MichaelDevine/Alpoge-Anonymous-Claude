module
public import Proofs.General.AuxLemmas1287
public import Proofs.General.AuxLemmas1291
public import Proofs.General.AuxLemmas1285
public import Proofs.Weierstrass.WeierstrassNumberFieldPadicIff

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real CongruenceSubgroup

private lemma aux_le_lem_275 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : aux_sym_7981 ε K T ≤ aux_sym_7981 ε K N := by
  unfold aux_sym_7981
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma aux_le_lem_8968 {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ aux_sym_7981 ε K T := by
  unfold aux_sym_7981
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma aux_le_lem_6917 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (h_step_37502 : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * aux_sym_7981 ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * aux_sym_7981 ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h_step_7376 : (T : ℝ) ≤ N := by exact_mod_cast h_step_37502
  have aux_sym_5417 : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) h_step_7376
  have h_step_8625 : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := aux_le_lem_275 hε hε' hK h_step_7376
  have hs0 := aux_le_lem_8968 (ε := ε) hK T
  gcongr

theorem aux_lem_19484 : auxDef_12345 := by
  intro h_step_32598 h_step_38537 h_step_18209 ε K hε hε' hK h_step_10543 W hΔ aux_sym_2099 N hN
  obtain ⟨L, M, f, c, D, hW, h_step_26114, hc, hP, hD, h_step_19628⟩ :=
    aux_lem_29688 h_step_18209 ε K hε hε' hK h_step_10543 W hΔ aux_sym_2099
  obtain ⟨hN1, h_step_37502⟩ := h_step_32598 W hΔ aux_sym_2099
  have h_step_38920 := h_step_38537 W hΔ aux_sym_2099
  rw [← hN] at hN1 h_step_37502 h_step_38920
  have hE : weierstrassPrimeDef_23 W (W.baseChange ℚ).LFunction := aux_lem_31646 W hΔ aux_sym_2099
  have h_step_9608 : aux_sym_5228 W ∣ M := aux_lem_27259 W M f _ hΔ hE hW.2.2.2.2
  have aux_sym_9572 : 1 ≤ aux_sym_5228 W := Nat.pos_of_dvd_of_pos h_step_37502 hN1
  exact ⟨L, M, f, c, D, hW, h_step_26114.trans (mul_dvd_mul_left 1728 h_step_37502),
    h_step_38920.trans (mul_dvd_mul_left 1728 h_step_9608), hc, hP, hD,
    h_step_19628.trans (aux_le_lem_6917 hε hε' hK aux_sym_9572 (Nat.le_of_dvd hN1 h_step_37502))⟩
end AuxNs3019
