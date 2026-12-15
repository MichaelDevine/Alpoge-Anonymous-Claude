import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic208
import Proofs.CoreArithmetic.ExplicitInequalitiesAbelianHeightsEq
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart4
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def coreArithmeticDef_706 (n : ℕ) : ℕ := AbcStatement.tower 3 (36 * n + 180)

def coreArithmeticDef_2278 (q t : ℕ) : ℕ := AbcStatement.tower 3 (4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)))

theorem core_arithmetic_eq_lem_22040 : IsCoreArithmeticEqPred1018 coreArithmeticDef_706 := fun n => Arithmetic2.core_arithmetic_eq_lem_16352 n

theorem core_arithmetic_eq_lem_15192 : IsCoreArithmeticLePred368 coreArithmeticDef_2278 := fun _ t hq =>
  Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232.core_arithmetic_prop_lem_3198 hq 1 t

private theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_eq_lem_398 : Computable coreArithmeticDef_706 :=
  (core_arithmetic_eq_lem_6576.comp (Computable.const 3)
    (Primrec.to_comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 36) Primrec.id)
      (Primrec.const 180)))).of_eq fun _ => rfl

theorem computable_eq_lem_884 : Computable₂ coreArithmeticDef_2278 := by
  have hp : Primrec₂ fun q t : ℕ => 4 * (1 + 50 * (q + 6) ^ 2 * (t + 2)) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 50)
        (linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 6)) (Primrec.const 2)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))))
  exact (core_arithmetic_eq_lem_6576.comp (Computable.const 3) hp.to_comp).of_eq fun _ => rfl

theorem core_arithmetic_prop_lem_344 :
    IsTendstoAbsExistsPred (coreArithmeticDef_2654 coreArithmeticDef_2278) ∧ IsProdLePred6 (coreArithmeticDef_1742 coreArithmeticDef_2278) ∧
      IsNcardAbsLePred24 (coreArithmeticDef_2574 coreArithmeticDef_706) ∧ IsCoreArithmeticLePred126 (coreArithmeticDef_2738 coreArithmeticDef_706) ∧
      IsCoreArithmeticLePred28 (coreArithmeticDef_2234 coreArithmeticDef_706) ∧
      IsLogNeZeroPred2 (coreArithmeticDef_896 (coreArithmeticDef_706 0)) ∧
      IsCoreArithmeticNeZeroPred2 (coreArithmeticDef_2020 (coreArithmeticDef_706 0)) ∧ IsPrimeSeparableCoeffNeZeroPred (coreArithmeticDef_1828 coreArithmeticDef_2278) ∧
      IsCardProdExistsPred8 (sumDef_372 coreArithmeticDef_706) ∧
      IsLogPrimeNcardNePred 10 (coreArithmeticDef_876 (coreArithmeticDef_706 63)) :=
  core_arithmetic_prop_lem_2800 core_arithmetic_eq_lem_22040 core_arithmetic_eq_lem_15192

theorem computable_eq_lem_160 :
    Computable₂ (sumDef_286 (coreArithmeticDef_2654 coreArithmeticDef_2278)) ∧ Computable₂ (coreArithmeticDef_1742 coreArithmeticDef_2278) ∧
      Computable (coreArithmeticDef_2574 coreArithmeticDef_706) ∧ Computable (coreArithmeticDef_896 (coreArithmeticDef_706 0)) ∧
      Computable₂ (coreArithmeticDef_2020 (coreArithmeticDef_706 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_1828 coreArithmeticDef_2278 x.1 x.2.1 x.2.2) ∧
      Computable (sumDef_372 coreArithmeticDef_706) ∧ Computable coreArithmeticDef_876 :=
  computable_eq_lem_346 computable_eq_lem_398 computable_eq_lem_884

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
