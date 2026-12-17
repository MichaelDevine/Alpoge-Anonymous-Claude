module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Measure.MeasureIntegralGalois20
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Polynomial.PolyMatrixDet40

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249

namespace GaloisNumberFieldNs109
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem sum_le_lem_270 {k : ℕ} (E : h.AuxNs4061 k) :
    h.W.AuxNs457 (AuxNs6798.lam E.z E.R) ∧ -h.auxDef_6549 (AuxNs6798.lam E.z E.R) ≤ ∑ v, h.aux_decl_136 (E.z v) := by
  have hw : ∀ i : AuxNs6798.AuxNs5479 E.R, h.W.AuxNs457 ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨aux_sym_10033.AuxNs4932.aux_lem_25029 hw, le_of_eq ?_⟩
  unfold AuxNs6798.lam
  rw [h.sum_eq_lem_453 _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AuxNs4158.finset_sum_eq_lem_76 (E.fin v) (E.int v), AuxNs6798.finset_sum_eq_lem_166 (E.R v)
    (fun a => h.auxDef_6549 ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.auxDef_6549 ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end GaloisNumberFieldNs109

end aux_sym_9833.Field
