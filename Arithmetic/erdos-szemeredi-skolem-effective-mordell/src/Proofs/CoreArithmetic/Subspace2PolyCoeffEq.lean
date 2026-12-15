module
public import Proofs.CoreArithmetic.Subspace2Poly136

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem poly_coeff_eq_lem_14 : PolyNatDegSumStruct := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [polyDef_136, mvpolyPolyDef_92, map_pow, zsmul_eq_mul, mul_comm]

end Arithmetic2.Roth.Subspace2
