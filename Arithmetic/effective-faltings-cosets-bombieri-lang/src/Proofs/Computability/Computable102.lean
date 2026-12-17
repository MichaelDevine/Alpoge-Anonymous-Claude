module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

private theorem computable_lem_94 :
    Primrec fun p : ℕ × ℕ × ℕ => auxDef_3678 p.1 p.2.1 p.2.2 := by
  unfold auxDef_3678
  have hk : Primrec fun p : ℕ × ℕ × ℕ => p.1 := Primrec.fst
  have hκ : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hC : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have h4 : Primrec fun p : ℕ × ℕ × ℕ => 4 * p.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 4) hκ
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hk h4) hC) (Primrec.const 8)

theorem aux_lem_33460 : computableDef_145 :=
  computable_lem_94.to_comp

end aux_sym_5167.AuxNs3164.AuxNs3439
