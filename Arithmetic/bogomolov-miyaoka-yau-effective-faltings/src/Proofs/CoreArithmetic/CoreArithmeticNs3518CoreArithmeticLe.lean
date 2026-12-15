import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic2590Part2
import Proofs.CoreArithmetic.CurveReductionCoreArithmetic2414
import Proofs.CoreArithmetic.EffectiveFormComputableSumMem
import Proofs.PolynomialRings.CurveReductionMvpolyPolyPrime
import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticLe

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3518

open Arithmetic2.V.EffectiveForm

def IsCoreArithmeticLePred20 (g d : ℕ) : ℕ := jump^[15] (jump^[8] (baseBound E.constantZero blockSize)) (g + d)

theorem core_arithmetic_prop_lem_1224 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    Arithmetic2.CurveReduction.FinrankStruct112 g d (IsCoreArithmeticLePred20 g d : ℕ) :=
  Arithmetic2.CurveReduction.core_arithmetic_prop_lem_2414 Arithmetic2.CurveReduction.EffectiveForm.core_arithmetic_prop_lem_724.witt_subspace_eq_lem_1448 hg d

theorem computable_exists_lem_48 : Computable₂ IsCoreArithmeticLePred20 :=
  (Arithmetic2.CurveReduction.computable_abs_eq_lem_2 (Arithmetic2.CurveReduction.computable_abs_eq_lem_2 Arithmetic2.CurveReduction.EffectiveForm.computable_eq_lem_426 8) 15).comp
    Primrec.nat_add.to_comp

theorem computable_le_lem_12 :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → Arithmetic2.CurveReduction.FinrankStruct112 g d (A g d) :=
  ⟨IsCoreArithmeticLePred20, computable_exists_lem_48, fun _ d hg => core_arithmetic_prop_lem_1224 hg d⟩

theorem core_arithmetic_le_lem_4784 : Arithmetic2.CurveReduction.MvpolyPolyPrimeSpectrumStruct12 :=
  Arithmetic2.CurveReduction.polynomial_rings_eq_lem_2506 Arithmetic2.CurveReduction.EffectiveForm.core_arithmetic_prop_lem_1684

theorem core_arithmetic_eq_lem_6906 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : Arithmetic2.CurveReduction.FinrankStruct112 g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := core_arithmetic_prop_lem_1224 hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (Arithmetic2.CurveReduction.EffectiveForm.core_arithmetic_le_lem_4764 (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3518
