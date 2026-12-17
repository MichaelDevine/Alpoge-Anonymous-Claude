import Proofs.WittVector.WittMvpolySubmoduleEqZero4
import Proofs.WittVector.WittMvpolySubmoduleLe22
import Proofs.WittVector.WittMvpolySubmoduleEq42
import Proofs.WittVector.WittMvpolySubmoduleEq43
import Proofs.WittVector.WittMvpolySubmodule91
import Proofs.WittVector.WittMvpolySubmodule95

namespace aux_sym_4781.AuxNs5543

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_decl_93 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : aux_sym_8528.auxDef_1888 p K n den num := by
  intro c t hn ht hden hnum h_step_36098
  exact ⟨linearMapCoeffSumDef p K n den num t, fun N A => aux_lem_29638 den num t N A,
    aux_eq_lem_10388 den num hn ht,
    fun τ t₀ γ A h0 hτ hA => mem_of_mvpoly_lem_62 den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => mem_of_mvpoly_lem_20 den num hn ht hden hnum h_step_36098 hb hA hV⟩

theorem aux_sym_6476 : aux_sym_8528.wittMvpolyPrimeDef_3 := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => aux_decl_93 p K n α β den num, aux_lem_25882 p K n, aux_lem_13761 p K n,
    aux_sym_6574 p K n, clear p K n⟩

end aux_sym_4781.AuxNs5543
