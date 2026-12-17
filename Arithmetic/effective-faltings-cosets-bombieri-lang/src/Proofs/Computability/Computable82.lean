import Proofs.Computability.Computable93
import Proofs.Computability.Computable80
import Proofs.General.AuxLeLemmas101
import Proofs.General.AuxLemmas1139

namespace aux_sym_5167.AuxNs3164.AuxNs3439

def auxDef_3270 (n : ℕ) : ℕ := aux_sym_4157.aux_sym_8097 3 (36 * n + 180)

def auxDef_10931 (q t : ℕ) : ℕ := aux_sym_4157.aux_sym_8097 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem aux_lem_28490 : auxDef_4824 auxDef_3270 := fun n => aux_sym_5167.aux_lem_21180 n

theorem aux_lem_19602 : auxDef_10262 auxDef_10931 := fun _ t hq =>
  aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781.aux_lem_27359 hq 1 t

private theorem computable_lem_48 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_lem_245 : Computable auxDef_3270 :=
  (aux_lem_8500.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem computable_lem_565 : Computable₂ auxDef_10931 := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (computable_lem_48.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (aux_lem_8500.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem aux_lem_2621 :
    tendstoNhdsFilterDef_6 (auxDef_12883 auxDef_10931) ∧ finsetProdDef_8 (auxDef_8269 auxDef_10931) ∧
      auxDef_9726 (auxDef_12560 auxDef_3270) ∧ auxDef_3774 (auxDef_13259 auxDef_3270) ∧
      auxDef_1339 (auxDef_10715 auxDef_3270) ∧
      logDef_11 (auxDef_4248 (auxDef_3270 0)) ∧
      auxDef_1144 (auxDef_9675 (auxDef_3270 0)) ∧ polyPrimeFinsetDef_11 (auxDef_8716 auxDef_10931) ∧
      finsetCardProdDef_3 (finsetSumDef_84 auxDef_3270) ∧
      primeLogDef_3 10 (auxDef_4102 (auxDef_3270 63)) :=
  aux_lem_23848 aux_lem_28490 aux_lem_19602

theorem computable_lem_78 :
    Computable₂ (finsetSumDef_64 (auxDef_12883 auxDef_10931)) ∧ Computable₂ (auxDef_8269 auxDef_10931) ∧
      Computable (auxDef_12560 auxDef_3270) ∧ Computable (auxDef_4248 (auxDef_3270 0)) ∧
      Computable₂ (auxDef_9675 (auxDef_3270 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_8716 auxDef_10931 x.1 x.2.1 x.2.2) ∧
      Computable (finsetSumDef_84 auxDef_3270) ∧ Computable auxDef_4102 :=
  computable_lem_206 computable_lem_245 computable_lem_565

end aux_sym_5167.AuxNs3164.AuxNs3439
