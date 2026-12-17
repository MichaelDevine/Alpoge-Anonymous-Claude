import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly19
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq12
import Proofs.IntermediateField.IntermediateFieldDerivationPoly9
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq9
set_option autoImplicit false
open AuxNs5267.Val

theorem aux_sym_9017.AuxNs3441.aux_sym_7694 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : aux_sym_9017.prodDef_39 := by
  intro F K _ _ _ _ _ κ _ _ z D f m m0 s s0 kl O o
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  refine aux_sym_9017.AuxNs3441.AuxNs4019.prod_eq_of_derivation_mvpoly_lem (m := m) aux_sym_7649 aux_sym_1466 (fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => ?_) f s0 (fun O d π u => ?_) O o
  · obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, aux_sym_10583.aux_sym_9734 O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := AuxNs5267.AuxNs2529.aux_sym_8147 k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (eq_of_derivation_lem_431 D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (prod_eq_lem_4 ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [prod_eq_lem_4 ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (aux_lt_lem_1207 p) m)]
  · have : aux_sym_9017.aux_sym_6738 D O (m + 1) (s * π ^ (m + 1 - (m + 1) ⌈/⌉ (m + 1))) 1 := kl O d π u
    rwa [aux_sym_9017.AuxNs3441.AuxNs4019.aux_sym_145] at this
