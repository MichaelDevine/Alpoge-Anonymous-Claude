module
public import Proofs.Finset.ExpLogNnreal12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem AuxStruct14.aux_eq_lem_4346 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) : (t.trunc t.n).aux_sym_3831 = t.nnrealFinsetIndicatorDef g.K := by
  funext m μ
  simp only [AuxNs38.aux_sym_3831, AuxStruct14.trunc, AuxStruct14.nnrealFinsetIndicatorDef, AuxStruct14.aux_sym_8131, AuxStruct14.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.aux_sym_8806 i - t.aux_sym_8806 (i + L) <;> simp [h]

end aux_sym_9833
