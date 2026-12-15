module

public import Proofs.PolynomialRings.SchemeSettingSearchProcedure

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

private lemma computable_eq_lem_218 (hc : IsPolynomialRingsEqPred100) (h : IsPolynomialRingsExistsPred194) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma computable_sum_mem_lem_8 (hc : IsPolynomialRingsEqPred100) (h : IsPolynomialRingsExistsPred194) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have core_arithmetic_exists_lem_630 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computable_eq_lem_218 hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) core_arithmetic_exists_lem_630).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem computable_abs_eq_lem_4 : IsComputableEqPred120 := fun hc h =>
  (computable_sum_mem_lem_8 hc h).comp Computable.succ |>.of_eq fun _ => rfl

end Arithmetic2.V.SchemeSetting
