module
public import Proofs.Measure.MeasureIntegralComplex15

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs4048
open aux_sym_5167.AuxNs6785 aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs5776

private def auxDef_1412 : Fin 4 → ℤ := Pi.single 0 1

private def complexDef_155 : (Fin 4 → ℤ) → ℂ := fun x => if x = auxDef_1412 then 1 else 0

private lemma aux_mem_lem_503 : auxDef_1412 ∈ finsetDef_77 4 1 := by
  simp [finsetDef_77, aux_sym_3072, auxDef_1412, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma aux_eq_lem_10338 : complexNormSumDef_2 4 1 complexDef_155 = 1 := by
  unfold complexNormSumDef_2
  rw [Finset.sum_eq_single_of_mem auxDef_1412 aux_mem_lem_503]
  · simp [complexDef_155]
  · intro x _ hx
    simp [complexDef_155, hx]

private lemma aux_eq_lem_15531 : aux_sym_1195 4 1 complexDef_155 = 1 := by
  unfold aux_sym_1195 complexNormSumDef_9
  have h0 : ∀ x, x ≠ auxDef_1412 → ‖complexDef_155 x‖ = 0 := fun x hx => by simp [complexDef_155, hx]
  rw [Finset.sum_eq_single_of_mem auxDef_1412 aux_mem_lem_503 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem auxDef_1412 aux_mem_lem_503 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem auxDef_1412 aux_mem_lem_503 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem auxDef_1412 aux_mem_lem_503 (fun x _ hx => by simp [h0 x hx])]
  simp [complexDef_155]

end AuxNs5776

open AuxNs5776 in
theorem aux_lem_27968 : AuxNs5776 := by
  intro K hK ε hε
  have h := hK ε hε 1 complexDef_155 le_rfl
  rw [aux_eq_lem_15531, aux_eq_lem_10338] at h
  norm_num at h
  linarith

end aux_sym_5167.AuxNs6785.AuxNs4048
