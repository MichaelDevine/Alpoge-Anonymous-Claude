module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

theorem core_arithmetic_eq_lem_10294 : IsPolynomialRingsEqPred520 := by
  intro h_step_hyp_30200 h_step_hyp_44334 f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := h_step_hyp_44334 f (h_step_hyp_30200 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end Arithmetic2.Deduction.BinaryValues
