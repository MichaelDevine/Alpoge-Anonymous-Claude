module
public import Proofs.Measure.MeasureZmodPrimeLe83

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4250
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

theorem aux_eq_lem_1580 {N' : Finset (OnePoint (aux_sym_7932 p))} {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ N')
    (z : OnePoint (aux_sym_7932 p) → M.F) (x : M.F) (ξ : aux_sym_3096 p M) [DecidableEq (OnePoint (aux_sym_7932 p))] :
    AuxNs4528.AuxNs6552 (insert s N') (Function.update z s x) ξ = AuxNs4528.AuxNs6552 N' z ξ + AuxNs4528.aux_sym_281 s x ξ := by
  unfold AuxNs4528.AuxNs6552
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', AuxNs4528.aux_sym_281 w (Function.update z s x w) ξ = ∑ w ∈ N', AuxNs4528.aux_sym_281 w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end aux_sym_9833.Cone.AuxNs4250
