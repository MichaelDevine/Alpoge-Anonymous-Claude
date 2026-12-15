module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

theorem log_exp_integral_le_lem (hx : 1 ≤ ArtinGaloisNs846.x) (ν : Fin ArtinGaloisNs846.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x,
        coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ^ 2 * Real.exp (-u) ≤
      (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) := by
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx
  have h_lt_hyp_964 : 0 ≤ (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_le_hyp_146 : ∀ u, u < (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η →
      coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u = 0 := by
    intro u hu
    simp [coreArithmeticDef_2130, not_le.mpr hu]
  have h_step_hyp_40944 : ∀ u, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ^ 2 ≤ (ArtinGaloisNs846.num ν : ℝ) ^ 2 := by
    intro u
    simp only [coreArithmeticDef_2130]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ArtinGaloisNs846.prop_fld_628 ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, f u ≤ (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)) from
    H (fun u => coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have core_arithmetic_eq_zero_lem_46 : ∀ u, u < (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η → f u = 0 := by
    intro u hu
    rw [hfe, h_le_hyp_146 u hu]
    ring
  have hfb : ∀ u, f u ≤ (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (h_step_hyp_40944 u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log ArtinGaloisNs846.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η) (Real.log ArtinGaloisNs846.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le h_lt_hyp_964, Set.uIcc_of_le diff_on_diff_exists_lem_8]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η) (Real.log ArtinGaloisNs846.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le diff_on_diff_exists_lem_8]
        exact Set.Icc_subset_Icc h_lt_hyp_964 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η), f u ≤
        ∫ u in (0 : ℝ)..((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo h_lt_hyp_964 h1 intervalIntegrable_const
        (fun u hu => (core_arithmetic_eq_zero_lem_46 u hu.2).le)
    have B : ∫ u in ((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)..Real.log ArtinGaloisNs846.x, f u ≤
        ∫ u in ((ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η)..Real.log ArtinGaloisNs846.x, (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (ArtinGaloisNs846.num ν : ℝ) ^ 2 * Real.exp (-Real.log ArtinGaloisNs846.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, f u ≤ ∫ u in (0 : ℝ)..Real.log ArtinGaloisNs846.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo diff_on_diff_exists_lem_8 hf intervalIntegrable_const
        (fun u hu => (core_arithmetic_eq_zero_lem_46 u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs1402
