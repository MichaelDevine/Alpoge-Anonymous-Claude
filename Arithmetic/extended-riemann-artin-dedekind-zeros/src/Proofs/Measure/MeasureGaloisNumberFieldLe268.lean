module

public import Proofs.Measure.MeasureGaloisNumberField218
public import Proofs.Measure.MeasurableMeasureIntegralEq45
public import Proofs.Scheme.MeasureSchemeGalois
public import Proofs.Measure.MeasureGaloisNumberFieldLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2340 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    F.γ - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (E.A • aux_sym_4646 F 0)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs5206.aux_le_lem_496 (L := L) hH
  obtain ⟨c₂, h₂⟩ := AuxNs5206.aux_le_lem_9456 (L := L)
  refine ⟨max (max c₁ c₂) (k + 3), fun E hE F => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 (k + 3) := hE.mono (le_max_right _ _)
  have hip := h₁ E h_step_20940 F
  have hb := h₂ E h_step_26162 F
  have hg := AuxNs5206.aux_eq_lem_3994 F
  obtain ⟨hcR, hZT, -⟩ := h_step_29921
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_45884 : E.sc.T ^ E.aux_sym_2847 ≤ E.g.β := E.aux_sym_7415.1.2.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_45884
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [AuxNs3964.A]
    exact Real.coe_toNNReal _ (by positivity)
  have h_step_51935 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hγ : F.γ = (E.A : ℝ) * aux_sym_10827 F.m' (E.aux_sym_8338 F.v) (F.e 0) := by
    rw [hg]; field_simp
  have h_step_36643 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZT
  have h_step_14050 : E.sc.e * E.sc.T ^ (k + 3) ≤ 1 := by
    have h1 : E.sc.T ^ (k + 3) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
    have h2 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
      have h_step_18917 : 0 < E.sc.T ^ E.aux_sym_2847 := by positivity
      calc E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 :=
            mul_le_mul_of_nonneg_right he h_step_18917.le
        _ = 1 := inv_mul_cancel₀ h_step_18917.ne'
    exact le_trans (mul_le_mul_of_nonneg_left h1 he0) h2
  have h_step_2030 : E.Z * E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have h_step_45489 : 0 < E.Z ^ k := by positivity
    have h3 : E.Z ^ (k + 1) ≤ E.sc.T ^ (k + 1) := pow_le_pow_left₀ (by linarith) h_step_36643 _
    rw [inv_eq_one_div, le_div_iff₀ h_step_45489]
    calc E.Z * E.sc.e * E.sc.T ^ 2 * E.Z ^ k = E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = E.sc.e * E.sc.T ^ (k + 3) := by ring
      _ ≤ 1 := h_step_14050
  have h_step_1806 : (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2) = E.g.β * (E.Z * E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_step_2030 (by linarith)
  have aux_sym_8976 : aux_sym_10827 F.m' (E.aux_sym_8338 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2 ≤ aux_sym_6129 F.B (aux_sym_4646 F 0) := by
    have := (abs_le.1 hip).1
    linarith
  have hmul : (E.A : ℝ) * (aux_sym_10827 F.m' (E.aux_sym_8338 F.v) (F.e 0) - E.sc.e * E.sc.T ^ 2) ≤
      (E.A : ℝ) * aux_sym_6129 F.B (aux_sym_4646 F 0) := mul_le_mul_of_nonneg_left aux_sym_8976 h_step_51935.le
  rw [hγ]
  nlinarith [hmul, hb, h_step_1806]

end aux_sym_10207.AuxNs3964.AuxNs2764

end
