import Proofs.Computability.Computable30
import Proofs.General.Sum7
import Proofs.MvPolynomial.MvpolyMatrixFinset

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_340

private theorem aux_lem_23562 {A G : ℕ → ℕ} (base : auxDef_7986 A) (k : ℕ)
    (hG : ∀ b, aux_sym_1727^[k] A b ≤ G b) : AuxStruct250 G :=
  base.2.1 G fun b => by
    have h := base.1.aux_sym_4452 0 k b
    rw [Nat.zero_add] at h
    exact h.trans (hG b)

private theorem aux_lem_32692 {K G : ℕ → ℕ} (hK : aux_sym_8606 K) (hG : ∀ b, aux_sym_1727 K b ≤ G b) :
    Lift K^[99] G := by
  refine ⟨hK.iterate (by norm_num), fun b => ?_⟩
  have e : 99 * 99 = 99 ^ 2 := by norm_num
  rw [← Function.iterate_mul, e]
  exact (hK.aux_sym_1554 (by norm_num) b).trans (hG b)

theorem aux_lem_32706 : auxDef_9066 → aux_sym_5167.V.AuxNs1934.auxDef_13840 → auxDef_10124 := by
  intro all aux_sym_3533 A base G' hG'
  have hK : aux_sym_8606 (aux_sym_1727^[9] A) := base.1.aux_sym_9103 9
  have aux_sym_6218 : auxDef_3679 (aux_sym_1727^[9] A) := all A base _ fun _ => le_rfl
  have h_step_28721 : AuxStruct250 (aux_sym_1727^[9] A) := aux_lem_23562 base 9 fun _ => le_rfl
  have h_step_4979 : AuxStruct250 (aux_sym_1727^[9] A)^[99] :=
    aux_lem_23562 base 9 fun b => by
      have h := hK.aux_sym_3857 (i := 1) (j := 99) (b := b) (b' := b) (by norm_num) le_rfl
      rw [Function.iterate_one] at h
      exact h
  have h_step_4728 : numberFieldPlaceMvpolyDef_2 (aux_sym_1727^[9] A)^[99] :=
    AuxNs2937.aux_lem_8265.quot _ _ ⟨hK, fun _ => le_rfl⟩ h_step_28721.aux_sym_5867.2.2.1 aux_sym_6218.1
  have lift : Lift (aux_sym_1727^[9] A)^[99] G' := aux_lem_32692 hK fun b => by
    have h := hG' b
    rw [Function.iterate_succ_apply'] at h
    exact h
  exact aux_sym_3533 aux_sym_5167.V.AuxNs417.aux_lem_15452 _ _ lift h_step_4728 h_step_4979.aux_sym_7738 h_step_4979.aux_sym_7374

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
