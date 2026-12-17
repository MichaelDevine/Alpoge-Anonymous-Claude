import Proofs.Computability.Computable43
import Proofs.Computability.Computable13

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.aux_sym_349

theorem aux_lem_13508 : computableDef_146 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem aux_lem_6421 : computableDef_125 := fun _ _ _ _ hf hg =>
  ⟨aux_sym_10502 hf hg, aux_sym_828 hf hg, aux_lem_67 hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem aux_lem_8122 : computableDef_190 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem aux_lem_21899 : computableDef_41 := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = aux_sym_8097 m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (aux_lem_8122 (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (aux_lem_67 (aux_sym_435 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end aux_sym_5167.E.AuxNs377
