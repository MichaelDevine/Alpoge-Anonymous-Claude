import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixDetExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardEq10
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart9
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrix
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumIff92
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittPrime
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq1202
import Proofs.AbelianHeights.CoreArithmeticNs2522Computable24

namespace CoreArithmeticNs2522

open Matrix

theorem core_arithmetic_eq_lem_10454 (p : IsComputableExistsPred190) (q : IsDiscrFinrankMatrixExistsPred2) : IsComputableExistsPred112 := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ matrixMatrixDef_12 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, IsCoreArithmeticMemPred22⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, IsCoreArithmeticMemPred22⟩

theorem core_arithmetic_eq_lem_24582 : IsCoreArithmeticEqPred1104 := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := computable_exists_lem_2 h
  have p := core_arithmetic_eq_lem_9628 (core_arithmetic_prop_of_computable_lem_22 (matrix_linear_eq_lem_12824 computable_eq_lem_1186) hM hC h level)
    wittPrimeDef MatrixCardStruct
  ⟨core_arithmetic_eq_lem_10454 p (witt_subspace_prop_of_computable_lem abelian_heights_eq_lem_1450 hM hC h),
    core_arithmetic_eq_lem_25044 p (combinatorics_graph_prop_of_computable_lem_14 abelian_heights_eq_lem_1450 hM hC h level)⟩

end CoreArithmeticNs2522
