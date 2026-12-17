import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyMatrixDetEq18
set_option autoImplicit false

theorem aux_sym_7646.aux_lem_2147 : aux_sym_7646.AuxNs1834 := by
  intro N c A _ G κ j
  have r := fun f => (aux_sym_7646.aux_sym_10471.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (aux_sym_7646.aux_sym_10471.aux_sym_378 _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), aux_sym_7646.aux_sym_10471.aux_sym_11028 G _, aux_sym_7646.aux_sym_10471.aux_sym_90 G κ j, fun d h i => ?_,
    fun B _ ψ f => aux_sym_7646.aux_sym_10471.aux_decl_78 G _ ψ f⟩
  have q := aux_sym_7646.aux_sym_10471.aux_decl_42 (Fin.cons j κ) (fun l : Fin (c + 1) => (aux_sym_7646.aux_sym_10471.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
