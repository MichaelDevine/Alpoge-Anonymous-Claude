import Proofs.NumberField.NumberFieldPlaceMvpoly28
import Proofs.General.AuxLemmas255
import Proofs.Computability.Computable23
import Proofs.Computability.Computable37

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

private theorem computable_sum_mem_lem_3 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_lem_262 : Computable (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515) := by
  have hB : Computable E.aux_sym_9577 := E.AuxNs377.aux_lem_16319.2 _ _ E.aux_sym_5792.aux_lem_32065 E.AuxNs377.aux_lem_16319.1
  have hs : Computable aux_sym_10515 := E.AuxNs377.aux_lem_6262 E.AuxNs377.aux_lem_13508 E.AuxNs377.aux_lem_6421
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.aux_sym_9577 (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computable_sum_mem_lem_3 term).comp (add 1))

end aux_sym_5167.aux_sym_3096.aux_sym_7037
