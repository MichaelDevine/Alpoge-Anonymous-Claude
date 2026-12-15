import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmeticEq
import Proofs.CoreArithmetic.CorollariesCoreArithmetic718
import Proofs.CoreArithmetic.Arithmetic2Prime

namespace Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194

open AbcStatement Corollaries Corollaries.AbelianHeightsNs352 Corollaries.CoreArithmeticNs3564

theorem abelian_heights_eq_lem_3014 : IsSurjIffPred2 := core_arithmetic_eq_lem_22554 deriv_eq_lem_500

theorem abelian_heights_eq_lem_1932 : PrimeProdZmodStruct :=
  have hn := core_arithmetic_eq_lem_5232 deriv_eq_lem_500
  prime_eq_lem_8 abelian_heights_eq_lem_3224
    (abelian_heights_eq_lem_2376 polynomial_rings_eq_lem_3828) core_arithmetic_eq_lem_24924
    (abelian_heights_eq_lem_1646
      (abs_eq_lem_422 zeta_lseries_eq_lem_36
        (abelian_heights_eq_lem_1572 abelian_heights_eq_lem_3014 hn matrix_linear_eq_lem_10250)
        core_arithmetic_eq_lem_15412 core_arithmetic_eq_lem_24286)
      (abelian_heights_eq_lem_838 zeta_lseries_eq_lem_36 abelian_heights_eq_lem_3014 hn matrix_linear_eq_lem_10074))

theorem wittSubspaceDef_754 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ IsMatrixZmodExistsPred4 W p) :
    IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80 := by
  simpa [abelianHeightsDef_430] using core_arithmetic_eq_lem_1122 F W p hΔ hp h3 h

def abelianHeightsDef_384 (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem core_arithmetic_eq_lem_4646 (d n : ℕ) : ArtinGaloisNs1958 d (1 / (n + 1)) (abelianHeightsDef_384 d n) := Arithmetic2.core_arithmetic_eq_lem_6320 d n

theorem abelian_heights_eq_lem_1894 (d : ℕ) : ArtinGaloisNs1958 d (1 / 100) (abelianHeightsDef_384 d 99) := by
  have h := core_arithmetic_eq_lem_4646 d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := linearRecurrenceDef_70 (10 ^ 700) 120 d (abelianHeightsDef_384 d 99) D

theorem abelian_heights_prop_lem_128 (hS : IsArtinGaloisLePred48) (hI : FinrankPrimeStruct4) (hF : DiscrPrimeStruct6)
    (hE : IsZmodEqPred26) : DiscrFinrankPrimeStruct8 bound ∧ IsPrimeNeZeroPred32 (bound 1 1) :=
  core_arithmetic_eq_lem_3314 hS hI hF hE _ abelian_heights_eq_lem_1894

end Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs194
