module
public import Proofs.Computability.Computable94

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

private theorem computable_lem_704 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem aux_eq_lem_15403 (m n : ℕ) : aux_sym_4157.aux_sym_8097 m n = (fun y : ℕ => 2 ^ y)^[m] n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

theorem aux_lem_8500 : computableDef_78 := by
  have h : Primrec fun p : ℕ × ℕ => (fun y : ℕ => 2 ^ y)^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (computable_lem_704.comp (Primrec.const 2) Primrec.snd).to₂
  have h₂ : Primrec₂ aux_sym_4157.aux_sym_8097 := h.of_eq fun p => (aux_eq_lem_15403 p.1 p.2).symm
  exact h₂.to_comp

end aux_sym_5167.AuxNs3164.AuxNs3439
