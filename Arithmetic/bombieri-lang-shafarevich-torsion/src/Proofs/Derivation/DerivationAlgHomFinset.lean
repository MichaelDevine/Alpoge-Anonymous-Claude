module
public import Proofs.Derivation.DerivationMvpolyMatrix47

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540

open AuxNs1443

public theorem aux_lem_31581 : derivationAlgHomDef_8 := by
  intro R K _ _ _ g F B _ _ _ _ π f i d aux_sym_5952 hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.aux_sym_9004 f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ aux_sym_5952 (key.trans (mul_comm _ _))

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2540
