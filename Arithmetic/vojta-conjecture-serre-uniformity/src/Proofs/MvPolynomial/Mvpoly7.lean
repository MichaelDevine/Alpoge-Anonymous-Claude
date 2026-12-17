module
public import Proofs.WittVector.WittNumberFieldMvpoly18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V (aux_sym_636)

theorem aux_lem_147 : mvpolyRingHomEvalDef := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, aux_sym_636]
  | add p q hp hq => simp only [specialize, aux_sym_636, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, aux_sym_636, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
