import Proofs.WittSubspace.EffectiveFormCardLePred42
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart6

namespace Arithmetic2.CurveReduction.EffectiveForm
open Arithmetic2.V.EffectiveForm

private theorem computable_sum_mem_lem_16 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_eq_lem_426 : Computable (baseBound E.constantZero blockSize) := by
  have hB : Computable E.constantZero := E.CoreArithmeticNs190.core_arithmetic_eq_lem_12588.2 _ _ E.ConstantFamily.computable_eq_lem_1272 E.CoreArithmeticNs190.core_arithmetic_eq_lem_12588.1
  have hs : Computable blockSize := E.CoreArithmeticNs190.computable_eq_lem_276 E.CoreArithmeticNs190.core_arithmetic_eq_lem_10444 E.CoreArithmeticNs190.core_arithmetic_eq_lem_4956
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (E.constantZero (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2)) ((computable_sum_mem_lem_16 term).comp (add 1))

end Arithmetic2.CurveReduction.EffectiveForm
