import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmetic558
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmeticLePart2

namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

namespace CoreArithmeticNs2356

theorem computable_eq_lem_916 : Computable fun n : ℕ => n :=
  Computable.id

theorem computable_eq_lem_818 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_eq_lem_1218 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_eq_lem_252 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computable_eq_lem_1250 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_eq_lem_1184 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  linear_recurrence_eq_lem_46.to_comp.comp hf hg

theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have core_arithmetic_exists_lem_630 : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 core_arithmetic_exists_lem_630).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computable_eq_lem_900 {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  computable_abs_eq_lem_10.to_comp.comp hf

end CoreArithmeticNs2356

open CoreArithmeticNs2356 in
theorem core_arithmetic_eq_lem_22688 : CoreArithmeticNs2356 := by
  intro B hB
  have hD := computable_eq_lem_586 3
  have hK := computable_eq_lem_1316 3
  simp only [abelianHeightsDef, coreArithmeticDef_2116, polynomialRingsDef_354, polynomialRingsDef_208, matrixLinearDef_290, IsCardLePred44, wittSubspaceDef_312, wittSubspaceDef_336, wittSubspaceDef_772, wittSubspaceDef_242,
    wittSubspaceDef_852, wittSubspaceDef_902, IsCoeffNatDegTotDegLePred, absDef_218, absDef_384, WittSubspaceNs70.MatrixLinearNs1090, coreArithmeticDef_558, wittSubspaceDef_166, E.constantH, E.constantC, ConstantTuple.constantSizeC]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computable_eq_lem_916
    | apply computable_eq_lem_900
    | apply computable_eq_lem_818
    | apply computable_eq_lem_1218
    | apply computable_eq_lem_252
    | apply computable_eq_lem_1250
    | apply computable_eq_lem_1184
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
