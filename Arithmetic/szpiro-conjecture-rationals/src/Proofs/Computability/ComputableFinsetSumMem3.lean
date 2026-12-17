module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037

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

private theorem computable_lem_262 {B aux_sym_10515 : ℕ → ℕ} (hB : Computable B) (hs : Computable aux_sym_10515) :
    Computable (finsetSumDef_54 B aux_sym_10515) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computable_sum_mem_lem_3 term).comp (add 1))

private theorem computable_lem_421 (aux_sym_5952 : computableDef_3) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (aux_sym_1727^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact aux_sym_5952 _ (computable_lem_421 aux_sym_5952 hG n)

theorem aux_lem_10148 : AuxNs6147 := by
  intro aux_sym_5952 B aux_sym_10515 hB hs aux_sym_3246
  have he : Computable (auxDef_3659 B aux_sym_10515) :=
    computable_lem_421 aux_sym_5952 (computable_lem_262 hB hs) 7
  exact ⟨he, auxDef_3659 B aux_sym_10515, auxDef_4561 (auxDef_3659 B aux_sym_10515), he, he.comp Primrec.nat_add.to_comp,
    aux_sym_3246.2.1⟩

end aux_sym_5167.V.aux_sym_7037
