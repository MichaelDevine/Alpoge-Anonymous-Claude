module
public import Proofs.NumberField.NumberFieldPolyFinrank17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_9422 : polyRingHomComplexDef_5 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [auxDef_14154, coeffDef_3, map_pow, zsmul_eq_mul, mul_comm]

end aux_sym_5167.AuxNs191.AuxNs380
