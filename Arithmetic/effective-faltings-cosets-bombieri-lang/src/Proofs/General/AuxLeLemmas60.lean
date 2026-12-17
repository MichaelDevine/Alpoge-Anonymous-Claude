import Proofs.Computability.Computable30
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.aux_sym_340 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937

namespace AuxNs2668

theorem aux_le_lem_1917 {A G' : ℕ → ℕ} (hG' : ∀ b, aux_sym_1727^[8] A b ≤ G' b) (b : ℕ) :
    aux_sym_1727^[4] (aux_sym_1727^[4] A) b ≤ G' b := by
  rw [← Function.iterate_add_apply]
  exact hG' b

theorem aux_lem_16910 {G : ℕ → ℕ} (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141) (aux_sym_8097 : AuxNs6786 G) :
    AuxNs5983 (aux_sym_1727^[4] G) AuxNs6852 := fun G' hG' => by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, aux_sym_7413, -⟩ := loc _ fun _ => le_rfl
  have top : ∀ b, (aux_sym_1727^[3] G)^[99 ^ (0 + 1)] b ≤ G' b := fun b =>
    ((h.aux_sym_9103 3).aux_sym_1554 (by norm_num) b).trans (by
      rw [← Function.iterate_succ_apply' aux_sym_1727 3 G]
      exact hG' b)
  exact aux_lem_8265.fld_2939 aux_lem_7616.mono aux_lem_8265.base aux_lem_8265.minpoly aux_sym_6007.tangent _ _ _ _
    (aux_decl_543 h 0 top) la ta aux_sym_7413 aux_sym_8097 (aux_lem_7759 aux_lem_8265 h loc)

end AuxNs2668

theorem aux_lem_25157 (aux_sym_8097 : auxDef_3784) : AuxNs2668 := fun A base G' hG' => by
  have hA : aux_sym_8606 A := base.1
  have loc : AuxNs5983 (aux_sym_1727^[4] A) aux_sym_141 := aux_lem_19701 hA base.2.2.1 4
  exact AuxNs2668.aux_lem_16910 (hA.aux_sym_9103 4) loc (aux_sym_8097 A base _ fun _ => le_rfl) G'
    (AuxNs2668.aux_le_lem_1917 hG')

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
