import Proofs.Matrix.MatrixDetComplex30
import Proofs.Matrix.MatrixDetComplex49
import Proofs.NumberField.NumberFieldMatrixDetEq3
import Proofs.NumberField.NumberFieldMatrixFinrankIff
import Proofs.NumberField.NumberFieldMatrixFinrankExists2
import Proofs.NumberField.NumberFieldPolyMatrixNeZero4
import Proofs.Computability.Computable24
import Proofs.Matrix.MatrixTraceLinearMap3
import Proofs.Matrix.MatrixSubringNorm
import Proofs.NumberField.NumberFieldFinrankRingHom5

namespace AuxNs4304

open Matrix

theorem aux_lem_13521 (p : computableDef_162) (q : numberFieldMatrixDetDef_11) : computableListDef_9 := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ auxDef_170 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, aux_sym_5172⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, aux_sym_5172⟩

theorem aux_lem_31753 : auxDef_5302 := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := computable_exists_lem h
  have p := aux_lem_12448 (of_computable_lem_28 (aux_lem_30405 aux_lem_29976) hM hC h level)
    aux_decl_143 aux_decl_115
  ⟨aux_lem_13521 p (of_computable_lem_3 aux_lem_14706 hM hC h),
    aux_lem_32446 p (of_computable_lem_62 aux_lem_14706 hM hC h level)⟩

end AuxNs4304
