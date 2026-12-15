module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_le_lem_1744 (E : SchemesCurvesNs564 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.exp_eventually_lem_18
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ h_mem_hyp_3552) hlo

theorem artin_galois_eq_lem_1042 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, ArtinDedekindLSeries.ConvexMeasureNs1540 E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_le_hyp_3136 := artin_galois_le_lem_1744 E
  have h_exp_hyp_66 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.prop_fld_1228
    unfold SchemesCurvesNs564.Υ
    push_cast
    exact h
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_hyp_4088 : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_hyp_2766 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_lt_hyp_1066 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold ArtinDedekindLSeries.ConvexMeasureNs1540 at hadm ⊢
  obtain ⟨-, h_step_hyp_11334⟩ := hadm
  obtain ⟨h_step_hyp_57970, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast h_lt_hyp_1066
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast h_le_hyp_4088
    have h_le_hyp_10196 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_11730
    have h_le_hyp_15214 : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one h_le_hyp_3136)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with h_le_hyp_814 | h_le_hyp_814
      · have h_step_hyp_47278 : E.Υ = 1 := by omega
        have h_step_hyp_60942 : F.q₁ = F.q :=  by rw [F.q₁_eq, h_step_hyp_47278, Nat.div_one]
        rw [h_step_hyp_47278] at h_step_hyp_57970 h_le_hyp_15214
        rw [h_step_hyp_60942]
        push_cast at h_step_hyp_57970 h_le_hyp_15214
        have h := mul_le_mul_of_nonneg_left h_le_hyp_15214 ha.le
        linarith
      · have h_le_hyp_12376 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
        set a := E.sc.Y ^ F.m with h_step_hyp_7092
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left h_le_hyp_15214 ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have h_ne_zero_hyp_1600 : (0 : ℝ) < F.q₁ := by exact_mod_cast h_le_hyp_4088
    have diff_on_diff_exists_lem_8 : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log h_ne_zero_hyp_1600 (by exact_mod_cast h_le_hyp_2766)
    exact le_trans (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg _)) h_step_hyp_11334

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414.ArtinGaloisNs2912

end
