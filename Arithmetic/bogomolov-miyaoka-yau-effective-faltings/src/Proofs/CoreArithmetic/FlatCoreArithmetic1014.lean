import Proofs.PolynomialRings.OverLogNeZeroPart2
import Proofs.WittSubspace.CoreArithmeticNs6WittSubspace320

namespace Arithmetic2.Flat
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs6

def coreArithmeticDef_1014 (n a : ℕ) : ℕ → ℕ := polynomialRingsDef_60 n (polynomialRingsDef_330 n) a

def IsCoreArithmeticLePred244 : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → FinrankLogCardStruct2 (polynomialRingsDef_530 n) n a (coreArithmeticDef_1014 n a)

theorem core_arithmetic_eq_lem_16540 (flat : AbelianHeightsStruct108) (slope : CoreArithmeticNs910) : IsCoreArithmeticLePred244 := fun _ _ hn hna =>
  ConstantTuple.PolynomialRingsNs1018.Over.polynomial_rings_prop_lem_1462 flat hn hna (witt_subspace_prop_lem_320 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end Arithmetic2.Flat
