import Proofs.General.NnrealDefs2
import Proofs.Finset.FinsetListOption
import Proofs.General.AuxEqLemmas42
import Proofs.Measure.MeasureIntegralMatrix4
import Proofs.Topology.ZmodTendstoEventuallyEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_le_lem_8539 {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m : ℕ} (hyp : AuxNs3967.AuxNs327 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have aux_sym_9946 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end aux_sym_5167.E.AuxStruct286
