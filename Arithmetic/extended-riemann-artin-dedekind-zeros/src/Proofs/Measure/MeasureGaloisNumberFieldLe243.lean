module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldLe121

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747.MeasureGaloisNs201
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3119 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (a : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), E.AuxNs2627 m a q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := aux_le_lem_9199 (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hF.1, hF.2.1, E.g, E.aux_sym_7415, E.fld_2971, hF.2.2.2.1⟩
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) aux_sym_514 aux_sym_7163 aux_sym_7163 hF.2.2.2.2 hX
  rw [aux_sym_10020.aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 aux_sym_514
    have hpos : 0 < E.sc.T ^ E.aux_sym_2847 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (AuxNs3964.AuxNs149.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_52626 : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_step_1067 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left aux_sym_5944 (pow_nonneg (by linarith) 3)
  have hsq : aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) (by positivity) two_ne_zero).1 hsq

end aux_sym_10207.AuxNs3964.AuxNs1747.MeasureGaloisNs201

end
