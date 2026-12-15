import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart7
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDeriv

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_10444 : IsCoreArithmeticEqPred2144 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem core_arithmetic_eq_lem_4956 : ComputableStruct6 := fun _ _ _ _ hf hg =>
  ⟨mvpoly_poly_deriv_exists_lem_52 hf hg, matrix_det_eq_zero_lem_2 hf hg, computable_eq_lem hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem core_arithmetic_eq_lem_6266 : ComputableStruct10 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem core_arithmetic_eq_lem_16880 : IsComputableEqPred32 := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = tower m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (core_arithmetic_eq_lem_6266 (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computable_eq_lem (computable_eq_lem_58 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end Arithmetic2.E.CoreArithmeticNs190
