module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3196

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}

theorem integral_exp_le_of_alg_hom_lem (hx : 1 ≤ AuxStruct101.x) (ν : Fin AuxStruct101.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log AuxStruct101.x,
        aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ^ 2 * Real.exp (-u) ≤
      (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) := by
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have aux_sym_5417 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx
  have h_step_24146 : 0 ≤ (AuxStruct101.start ν : ℝ) * AuxStruct101.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_step_548 : ∀ u, u < (AuxStruct101.start ν : ℝ) * AuxStruct101.η →
      aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u = 0 := by
    intro u hu
    simp [aux_sym_7892, not_le.mpr hu]
  have h_step_36160 : ∀ u, aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ^ 2 ≤ (AuxStruct101.num ν : ℝ) ^ 2 := by
    intro u
    simp only [aux_sym_7892]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast AuxStruct101.fld_838 ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, f u ≤ (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-((AuxStruct101.start ν : ℝ) * AuxStruct101.η)) from
    H (fun u => aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have aux_sym_706 : ∀ u, u < (AuxStruct101.start ν : ℝ) * AuxStruct101.η → f u = 0 := by
    intro u hu
    rw [hfe, h_step_548 u hu]
    ring
  have hfb : ∀ u, f u ≤ (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (h_step_36160 u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log AuxStruct101.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((AuxStruct101.start ν : ℝ) * AuxStruct101.η) (Real.log AuxStruct101.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((AuxStruct101.start ν : ℝ) * AuxStruct101.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le h_step_24146, Set.uIcc_of_le aux_sym_5417]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((AuxStruct101.start ν : ℝ) * AuxStruct101.η) (Real.log AuxStruct101.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le aux_sym_5417]
        exact Set.Icc_subset_Icc h_step_24146 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((AuxStruct101.start ν : ℝ) * AuxStruct101.η), f u ≤
        ∫ u in (0 : ℝ)..((AuxStruct101.start ν : ℝ) * AuxStruct101.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo h_step_24146 h1 intervalIntegrable_const
        (fun u hu => (aux_sym_706 u hu.2).le)
    have B : ∫ u in ((AuxStruct101.start ν : ℝ) * AuxStruct101.η)..Real.log AuxStruct101.x, f u ≤
        ∫ u in ((AuxStruct101.start ν : ℝ) * AuxStruct101.η)..Real.log AuxStruct101.x, (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (AuxStruct101.num ν : ℝ) ^ 2 * Real.exp (-Real.log AuxStruct101.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, f u ≤ ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo aux_sym_5417 hf intervalIntegrable_const
        (fun u hu => (aux_sym_706 u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end aux_sym_10207.AuxNs3196
