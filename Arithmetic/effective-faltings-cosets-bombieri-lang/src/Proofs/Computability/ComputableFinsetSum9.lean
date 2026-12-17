module

public import Proofs.MvPolynomial.MvpolyComputableFinset5

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

private lemma computable_lem_116 (hc : computableDef_18) (h : auxDef_5887) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma computable_finset_mem_lem_6 (hc : computableDef_18) (h : auxDef_5887) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have aux_sym_5024 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computable_lem_116 hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) aux_sym_5024).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem aux_lem_23081 : computableDef_150 := fun hc h =>
  (computable_finset_mem_lem_6 hc h).comp Computable.succ |>.of_eq fun _ => rfl

end aux_sym_5167.V.aux_sym_956
