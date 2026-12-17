module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

theorem aux_lem_3824 : auxDef_6016 := by
  intro hT k K _ _ _ R x B hR L G V Q hL hQ ⟨U, hU⟩
  have hx : ∀ F : k[X], F ≠ 0 → aeval x F ≠ 0 := fun F hF h => hR.transcendental ⟨F, hF, h⟩
  rcases eq_or_ne Q 0 with rfl | h_step_17208
  · obtain rfl : L = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun b hb => hQ b (hL b hb) (eval_zero)
    simp [polyListEvalDef]
  have hP : aeval x (polyListProdDef L) ≠ 0 :=
    hx _ (List.prod_ne_zero (by simp [X_sub_C_ne_zero]))
  have h1 : aeval x V * aeval x Q + aeval x (polyListProdDef L) * aeval x U = 1 := by
    have h := congrArg (aeval x) hU
    simp only [map_sub, map_one, map_mul] at h
    linear_combination -h
  have hsplit : aeval x G / (aeval x (polyListProdDef L) * aeval x Q) =
      aeval x (G * V) / aeval x (polyListProdDef L) + aeval x (G * U) / aeval x Q := by
    rw [div_add_div _ _ hP (hx Q h_step_17208), map_mul, map_mul]
    congr 1
    linear_combination -aeval x G * h1
  rw [hsplit, map_add, hT k K R x B hR L _ hL, hR.reg _ _ hQ, add_zero]

end aux_sym_5167.aux_sym_3096.AuxNs150
