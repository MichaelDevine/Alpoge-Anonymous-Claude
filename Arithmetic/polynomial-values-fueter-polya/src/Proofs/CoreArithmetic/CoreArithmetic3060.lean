import Proofs.AbelianHeights.SerreUniformityRat
import Proofs.AbelianHeights.CoreArithmeticNs122PrimeSpectrumAbs

open Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122

theorem Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122.core_arithmetic_prop_lem_3060 {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    SerreUniformityRatAbove (2 ^ 2 ^ l) ∧ IsPrimeInjZmodExistsPred (2 ^ 2 ^ l) :=
  prime_ne_zero_lem_42 hk hl

theorem core_arithmetic_eq_lem_11616 : SerreUniformityRatAbove (2 ^ 2 ^ 161) :=
  (core_arithmetic_prop_lem_3060 (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem core_arithmetic_eq_lem_7256 : IsPrimeInjZmodExistsPred (2 ^ 2 ^ 161) :=
  (core_arithmetic_prop_lem_3060 (k := 150) (l := 161) (by norm_num) (by norm_num)).2
