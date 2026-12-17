module

public import Proofs.Measure.MeasureMatrixEventually3
public import Proofs.Finset.LogNnrealFinsetLe4
public import Proofs.General.LogLe55

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem log_le_lem_445 (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem aux_lem_25186 {C : ℝ} (hC : 200 ≤ C) : d.logFinsetSumDef_19 C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.aux_sym_5734) ≤ C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.aux_sym_5734) := by
    have := log_le_lem_445 E.aux_sym_5734
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := AuxNs4796.aux_lem_504 d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => AuxNs4796.aux_le_lem_6139 d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold logFinsetSumDef_25
    linarith
  · have h := AuxNs4796.aux_lem_504 d E ν hc hp hd hν
      (fun j => d.aux_decl_785 (auxDef_3996 (E.z v₀) (E.R v₀)) (matrixDef_321 (p.2 / p.1) (E.R v₀))
          ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) -
        aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 (aux_sym_154 p)).step (E.aux_sym_5734 - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => AuxNs4796.log_le_lem_821 d E hp hv₀ hlt hj)
    have hs := AuxNs4796.log_finset_mem_lem_4 d (AuxNs4796.aux_lem_3719 E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold logFinsetSumDef_25
    nlinarith

end aux_sym_9833.AuxNs263
