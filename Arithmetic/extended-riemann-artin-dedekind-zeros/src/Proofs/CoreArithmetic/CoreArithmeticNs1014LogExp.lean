module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014

open ArtinDedekindLSeries.TensorLiouvilleNs168

theorem log_prop_of_exp_lem {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (AbelianHeightsNs136.IsCoreArithmeticLtPred22 f).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · intro a b hab
    simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have h_inj_hyp_240 : f k ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]
    obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := hw k h_inj_hyp_240
    refine ⟨core_arithmetic_exists_lem_758, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact schemes_curves_mem_lem_272
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold logDef_38
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716.CoreArithmeticNs1014
