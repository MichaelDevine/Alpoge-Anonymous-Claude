module
public import Proofs.Computability.Computable88

@[expose] public section

namespace aux_sym_5167.AuxNs1607.AuxNs3439

namespace AuxNs2268

theorem computable_finset_mem_lem_7 {B : ℕ → ℕ → ℕ} (hB : Primrec₂ B) :
    Primrec₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have aux_sym_5024 : Primrec₂ fun (δ : ℕ) (p : ℕ × ℕ) => p.2 + B δ p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hB.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have hrec := Primrec.nat_rec (Primrec.const 0) aux_sym_5024
  refine hrec.of_eq fun δ n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end AuxNs2268

open AuxNs2268 in
theorem aux_lem_14830 : AuxNs2268 := by
  intro B hB
  have hS := computable_finset_mem_lem_7 hB
  have h : Primrec₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 3))
      (hS.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
  exact h.of_eq fun δ d => rfl

end aux_sym_5167.AuxNs1607.AuxNs3439
