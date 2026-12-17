module

public import Proofs.Finset.FinsetCardOptionDefs2
import Proofs.Finset.FinsetCardSumEq10

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem sum_eq_lem_497 {𝓛 : aux_sym_4874} {x : ℕ} (P : AuxNs405 𝓛 x) (hψ : 𝓛.aux_decl_714) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418)
    (w : zmodDef 𝓛.T × (𝓛.aux_sym_4462 ⊕ Fin 𝓛.aux_sym_4055) → aux_sym_7815 (𝓛.l + 1)) :
    ∑ κ, aux_sym_294 (P.good κ) * (P.aux_sym_8509 κ).val E w =
      P.aux_sym_198 (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.aux_decl_164 (prodDef_15 E) z * aux_sym_294 (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [AuxNs405.aux_sym_198, aux_sym_215, @sum_eq_lem_218 Val.aux_sym_209]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← aux_sym_3711.sum_prod_eq_lem_31 (P.ok κ h) (aux_sym_3711.aux_decl_837 (P.ok κ h) hψ hb) E κ, aux_eq_lem_2840 h, one_mul]
    simp only [Sum.elim_inl, aux_eq_lem_2840 h, one_mul]
  · simp only [Sum.elim_inl, aux_sym_7818 h, zero_mul, sum_const_zero]

end
end aux_sym_4249.AuxNs385
