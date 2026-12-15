module
public import Proofs.WittSubspace.EffectiveFormCardLePred42

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs3590

private theorem sum_mem_lem_988 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_mem_lem_8 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_mem_lem_988]
  have core_arithmetic_exists_lem_630 : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + h p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hh.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const 0) core_arithmetic_exists_lem_630

private theorem computable_eq_lem_426 {B blockSize : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSize) :
    Computable (baseBound B blockSize) := by
  have hp : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have ht : Computable fun j => (B (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp (hB.comp hs) (Computable.const 1))
      (Primrec.nat_add.to_comp.comp hs (Computable.const 1))
  exact Primrec.nat_add.to_comp.comp hp
    ((computable_sum_mem_lem_8 ht).comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1)))

private theorem computable_eq_lem_994 (hj : IsComputableEqPred2) {G : ℕ → ℕ} (hG : Computable G) (n : ℕ) :
    Computable (jump^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact hj _ ih

end CoreArithmeticNs3590

open CoreArithmeticNs3590 in
theorem computable_eq_lem_416 : CoreArithmeticNs3590 := by
  intro hj B blockSize hB hs core_arithmetic_eq_lem_7230
  have core_arithmetic_eq_lem_15176 : Computable (vojtaBound B blockSize) := computable_eq_lem_994 hj (computable_eq_lem_426 hB hs) 7
  exact ⟨core_arithmetic_eq_lem_15176, vojtaBound B blockSize, wittSubspaceDef_390 (vojtaBound B blockSize), core_arithmetic_eq_lem_15176,
    core_arithmetic_eq_lem_15176.comp₂ Primrec.nat_add.to_comp, core_arithmetic_eq_lem_7230.2.1⟩

end Arithmetic2.V.EffectiveForm
