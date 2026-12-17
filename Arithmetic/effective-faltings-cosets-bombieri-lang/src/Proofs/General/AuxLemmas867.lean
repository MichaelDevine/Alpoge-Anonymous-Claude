module
public import Proofs.General.AuxLemmas232
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyLocalizationLt

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs5126

private theorem aux_lem_15917 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hG' : ∀ b, (aux_sym_1727^[8] G) b ≤ G' b) :
    Lift (aux_sym_1727^[3] G) G' := by
  refine ⟨hG.aux_sym_9103 3, fun b => ?_⟩
  have h4 : aux_sym_1727^[4] G = aux_sym_1727 (aux_sym_1727^[3] G) := Function.iterate_succ_apply' aux_sym_1727 3 G
  calc (aux_sym_1727^[3] G)^[99] b = (aux_sym_1727^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ aux_sym_1727 (aux_sym_1727^[3] G) b := (hG.aux_sym_9103 3).aux_sym_1554 (by   norm_num) b
    _ = aux_sym_1727^[4] G b := by rw [h4]
    _ ≤ aux_sym_1727^[4 + 4] G b := hG.aux_sym_4452 4 4 b
    _ ≤ G' b := hG' b

end AuxNs5126

theorem aux_lem_21755 : ∀ (h_step_51292 : auxDef_10315), AuxNs5126 := by
  intro size G hG hC G' hG'
  exact aux_sym_8946.aux_lem_6249 (aux_sym_1727^[3] G) G' (AuxNs5126.aux_lem_15917 hG hG')
    (size G hG hC (aux_sym_1727^[3] G) fun _ => le_rfl)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
