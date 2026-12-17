module
public import Proofs.Polynomial.PolyComputableCoeff

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439

private theorem computable_lem_48 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_211 :
    Primrec fun x : ℕ × ℕ × ℕ => auxDef_7264 x.1 x.2.1 x.2.2 :=
  computable_lem_48.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

private theorem computable_lem_725 :
    Primrec fun x : ℕ × ℕ × ℕ => auxDef_11682 x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
            (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) computable_lem_211))
    (Primrec.const 4)).of_eq fun _ => rfl

theorem aux_lem_7161 : computableDef_103 :=
  computable_lem_725.to_comp

end aux_sym_5167.AuxNs6011.AuxNs3439
