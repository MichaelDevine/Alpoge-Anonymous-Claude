module

public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Polynomial.PolyMatrixDet52
public import Proofs.Measure.MeasureMatrixDet24
public import Proofs.Measure.MeasureIntegrableIntegralLe35

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.LogFinsetNs10

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem log_sum_lem_2 : ∃ C : ℝ, ∀ (w : aux_sym_9833.AuxNs1686) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (aux_sym_9820 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_9820 v) R₀), (∀ v, w.A.AuxNs1526 (aux_sym_9820 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((auxDef_7061 hν aux_sym_9820 R₀ hz).aux_sym_228.aux_sym_347 ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (aux_sym_9820 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, aux_sym_2804 (aux_sym_9820 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := aux_sym_10207.aux_sym_4778.AuxNs6776.log_sum_le_lem_14
  refine ⟨C, fun w k ν hν aux_sym_9820 R₀ hz hfin hk hR H hH h_step_11153 h_step_12390 => ?_⟩
  let E : aux_sym_279.AuxNs3693 w.A k := aux_sym_9833.matrixDetDef_37 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) aux_sym_9820 R₀ hz hfin (Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)))
    (fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_439 (ν v))) (Finset.mem_univ v))
  have hoff : E.aux_sym_10349 ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [eq_of_matrix_lem_374 E.toAuxStruct29 (fun v => E.cast v)]
    simp [aux_sym_4479, E, aux_sym_9833.matrixDetDef_37, aux_sym_439, h_step_12390 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact h_step_11153 v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : auxDef_7061 hν aux_sym_9820 R₀ hz = E.toAuxStruct29 := rfl
  rw [hE, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end aux_sym_10207.AuxNs200.LogFinsetNs10
