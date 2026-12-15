module
public import Proofs.CoreArithmetic.ExplicitInequalitiesPrimeInjProd
public import Proofs.CoreArithmetic.CoreArithmeticNs1844NcardAbsLe

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open Arithmetic2.CoreArithmeticNs1844.CoreArithmeticNs2562 in
theorem core_arithmetic_lt_lem_444 : IsCoreArithmeticEqPred2776 := by
  intro c hT k hk N t ht
  have abs_exists_of_submodule_lem_2 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (coreArithmeticDef_566 k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) abs_exists_of_submodule_lem_2.le
  have hstart : 1 ≤ coreArithmeticDef_1364 c k := by simp [coreArithmeticDef_1364]
  have key := ncard_abs_le_lem_20
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((coreArithmeticDef_566 k : ℝ) / (t : ℝ) ^ k) hB (coreArithmeticDef_1364 c k) hstart (fun x hx => by
      calc _ ≤ (coreArithmeticDef_566 k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (coreArithmeticDef_566 k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((coreArithmeticDef_566 k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (coreArithmeticDef_566 k : ℝ) * N / (t : ℝ) ^ k := by ring

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
