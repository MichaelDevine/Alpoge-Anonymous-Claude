module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldLe403

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureIntegrableNs26

theorem aux_eq_zero_lem_1154 (g : aux_sym_6503) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    nnrealDef_131 g iA Q m μ = 0 := by
  simp [nnrealDef_131, aux_sym_6503.nnrealFinsetIndicatorDef_9, hm]

theorem aux_le_lem_4256 (g : aux_sym_6503) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    integralNnrealFinsetDef_3 n (nnrealDef_131 g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := exp_log_ne_zero_lem_15 g iA hQ
  set lo := expDef_47 g (iA + 1) with hlo
  set hi := expDef_47 g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.fld_2271
  have h_step_54627 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have h_step_17208 : (0 : ℝ) ≤ Q := by linarith
  have h_step_46905 : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.fld_2681]
    have h_step_53993 : 0 ≤ g.β * Q := mul_nonneg hb.le h_step_17208
    simp only [hhi, hlo, expDef_47]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 h_step_53993
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with h_step_15761
  have h_step_41509 : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_step_54627.le) μ
  have hnn : ∀ μ, 0 ≤ (nnrealDef_131 g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : nnrealDef_131 g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := h_step_54627.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have aux_sym_2202 : ∀ μ, (nnrealDef_131 g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : nnrealDef_131 g iA Q 0 μ = 0
    · simpa [h0] using h_step_41509 μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := h_step_54627.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [h_step_15761, Set.indicator_of_mem hmem]
      have ha : (nnrealDef_131 g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (nnrealDef_131 g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le h_step_54627 h1.le
        _ = lo⁻¹ := one_div lo
  have h_step_18528 : Integrable G := by
    rw [h_step_15761]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have h_step_55823 : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [h_step_15761, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg h_step_54627.le h_step_17208)
  have h_step_42613 : ∫ μ in Set.Ioi (0 : ℝ), (nnrealDef_131 g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (nnrealDef_131 g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) h_step_18528.integrableOn
            (Filter.Eventually.of_forall aux_sym_2202)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral h_step_18528 (Filter.Eventually.of_forall h_step_41509)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := h_step_55823
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr h_step_54627.le)
      _ = Q := by field_simp
  unfold integralNnrealFinsetDef_3
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h_step_17208
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact h_step_42613
    · intro m _ hm
      simp [aux_eq_zero_lem_1154 g iA Q hm]

end MeasureIntegrableNs26

namespace aux_sym_10159

theorem le_of_alg_hom_lem_82 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (α : κ) :
    integralNnrealFinsetDef_3 sc.n (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) ≤ aux_sym_5427 := by
  obtain ⟨-, h_step_8187, h_step_49029, -⟩ := AuxNs6536.aux_le_lem_2327 K
  exact (MeasureIntegrableNs26.aux_le_lem_4256 g (K.iA α) sc.n h_step_8187).trans h_step_49029

end aux_sym_10159

end aux_sym_9833.Field.AuxNs305.AuxNs6869
