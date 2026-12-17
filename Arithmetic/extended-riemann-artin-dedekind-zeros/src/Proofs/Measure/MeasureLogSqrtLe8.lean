module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureDistLogDefs
import Proofs.Metric.DistSqrtNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureLogNs11

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem aux_le_lem_7763 {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (h_step_36618 : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_15283 : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_49283 : T ≤ β := h_step_15283.trans hβ
  have h_step_45916 : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h_step_45916
  have hss : s ^ 2 = β := Real.sq_sqrt h_step_45916.le
  have h_step_18580 : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have h_step_52458 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have h_step_56032 : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_step_49283 h_step_45916.le)
    rw [Real.log_mul h_step_45916.ne' h_step_45916.ne'] at h1
    linarith
  have aux_sym_5417 : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_step_36347 : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have h_step_19930 : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have aux_sym_755 : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [aux_sym_755]
  have h_step_53901 : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)) h_step_36618 hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem aux_le_lem_4622 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ),
    aux_sym_7899 c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : aux_sym_1797 → Γ), AuxNs2909 Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.aux_sym_49 x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.aux_sym_49 (aux_decl_921 Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z aux_sym_5944 x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, h_step_49283, -, hΛ, -⟩ := hm.aux_sym_7415
  have hT := sc.aux_sym_5686
  have hz := hm.fld_935
  have h_step_3067 := hm.aux_sym_7790
  have hSc := hm.fld_767
  have h_step_45916 := g.fld_2271
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_36546 : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have h_step_54684 : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_17508 : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_17508
  have h_step_45884 : 2 ≤ g.β * sc.T := by nlinarith
  have hr : aux_sym_10207.AuxNs207.AuxNs1723.AuxNs1240 ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have h_step_24143 : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ h_step_24143; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := h_step_17508
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_step_21851 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := aux_sym_10207.AuxNs207.AuxNs1723.log_lem_72 hr hx hR (by nlinarith) aux_sym_5944.1 hη h_step_21851
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have h_step_38544 := aux_le_lem_7763 hT h_step_54684 (by linarith) (by linarith : z ≤ sc.T)
  have h_step_12873 : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have aux_sym_7858 : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine AuxNs1686.aux_sym_49.mono _ hP le_rfl (by linarith) (by linarith)

end aux_sym_10207.AuxNs4588.MeasureLogNs11
