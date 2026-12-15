import Proofs.AbelianHeights.ExplicitConstantsFormPoly
import Proofs.CoreArithmetic.CoreArithmeticUnitPart53
import Proofs.CombinatoricsGraph.CoreArithmeticNs3956AbsLe1944
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart5
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart7
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticUnitPart52

namespace Arithmetic2.ExplicitConstantsForm
open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def coreArithmeticDef_1928 (d n : ℕ) : ℕ := tower 2 (2500 * 2 ^ d * (n + 2))

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

theorem core_arithmetic_eq_lem_4678 (n : ℕ) : NaturalInequalityAt (1 / (n + 1)) (integerConstant n) := core_arithmetic_eq_lem_10600 n

theorem core_arithmetic_eq_lem_9692 (d n : ℕ) : ArtinGaloisNs1958 d (1 / (n + 1)) (coreArithmeticDef_1928 d n) := core_arithmetic_eq_lem_6320 d n

theorem core_arithmetic_eq_lem_22906 (d n : ℕ) : SharpInequalityAt d (1 / (n + 1)) (sharpConstant d n) := WittSubspaceWeightNs10.combinatorics_graph_eq_lem_3622 d n

theorem core_arithmetic_eq_lem_4452 : Primrec₂ tower := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = tower h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, tower]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((CoreArithmeticNs200.abs_le_lem_1678 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem core_arithmetic_eq_lem_20860 : Primrec integerConstant :=
  core_arithmetic_eq_lem_4452.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem core_arithmetic_eq_lem_6564 : Primrec₂ coreArithmeticDef_1928 :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower 2 (c * tower 1 d * (n + 2)) :=
    core_arithmetic_eq_lem_4452.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (core_arithmetic_eq_lem_4452.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem core_arithmetic_eq_lem_11346 : Primrec₂ sharpConstant :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => tower (c * (d + 1)) (d + n) :=
    core_arithmetic_eq_lem_4452.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end Arithmetic2.ExplicitConstantsForm
