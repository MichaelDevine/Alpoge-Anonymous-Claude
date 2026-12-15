import Proofs.WittSubspace.WittSubspaceNs82FieldMvpolyPolyPrime
import Proofs.WittSubspace.FLogNorm

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

def wittSubspaceDef_454 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def wittSubspaceDef_410 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + abelianHeightsDef_740 d

structure WittSubspaceNs1016 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  val_fld_2662 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  abelianHeightsDef_632 : ℤ
  IsCombinatoricsGraphLtPred14 : 𝓞 F
  wittSubspaceDef_140 : 𝓞 F
  wittSubspaceDef_288 : 𝓞 F
  val_fld_4300 : ℤ
  sumDef_122 : 𝓞 F
  poly_fld_4 : Polynomial (𝓞 F)
  poly_fld : Polynomial (𝓞 F)

namespace WittSubspaceNs1016
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def sum_eq_lem_32 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := wittSubspaceDef_454 (R.shift : 𝓞 F) G

def value_2 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := coeffSumDef_4 (R.sum_eq_lem_32 G) R.num R.den

def wittSubspaceDef_534 (R : WittSubspaceNs1016 F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure CoreArithmeticNs3170 (R : WittSubspaceNs1016 F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  schemes_curves_eq_lem_44 : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  sum_ne_zero_of_abs_lem : R.zeta * R.beta = R.val_fld_2662
  split : (R.abelianHeightsDef_632 : 𝓞 F) * R.value_2 G = (∏ j, R.part j ^ ex r j) * R.IsCombinatoricsGraphLtPred14
  artin_galois_eq_lem_1140 : R.wittSubspaceDef_140 * R.num + R.wittSubspaceDef_288 * R.den = R.val_fld_4300
  matrix_linear_eq_lem_10600 : R.poly_fld_4 * polyMvpolyPolyDef_2 (R.sum_eq_lem_32 G) + R.poly_fld * Polynomial.derivative (polyMvpolyPolyDef_2 (R.sum_eq_lem_32 G)) =
    Polynomial.C R.sumDef_122
  artin_galois_ne_zero_of_matrix_det_lem : R.den ≠ 0
  schemes_curves_iff_lem_148 : R.value_2 G ≠ 0
  val_fld_1806 : R.val_fld_2662 ≠ 0 ∧ R.abelianHeightsDef_632 ≠ 0 ∧ R.val_fld_4300 ≠ 0 ∧ R.sumDef_122 ≠ 0
  witt_subspace_ne_zero_lem_16 : coeffSumDef_4 (R.sum_eq_lem_32 G) 0 1 ≠ 0
  IsMvpolyPolySuppLePred16 : (R.sum_eq_lem_32 G).IsHomogeneous q
  coeff : ∀ i, logHeightFinrankDef_2 ((R.sum_eq_lem_32 G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  prop_fld_508 : logHeightFinrankDef_2 R.sumDef_122 ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  inf_place_finrank_fld : ∀ w : InfinitePlace F, AbcStatement.ht ((a : F) / b) - Module.finrank ℚ F * discrLogAbsDef_6 F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  finrank_log_le_fld : logHeightFinrankDef_2 R.num ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F + Real.log (Module.finrank ℚ F + q + 1)
  prop_fld_634 : logHeightFinrankDef_2 R.den ≤ AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F
  ideal_norm_ideal_le_fld : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * discrLogAbsDef_6 F
  core_arithmetic_eq_lem_21184 : Real.log |(R.val_fld_2662 : ℝ)| ≤ Module.finrank ℚ F * discrLogAbsDef_6 F
  finrank_le_fld_2 : logHeightFinrankDef_2 (R.value_2 G * R.zeta ^ r) ≤ logNorm (R.value_2 G) / Module.finrank ℚ F + r * discrLogAbsDef_6 F
  finrank_le_fld_6 : logHeightFinrankDef_2 R.beta ≤ (logHeightFinrankDef_2 (R.value_2 G) - logNorm (R.value_2 G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * discrLogAbsDef_6 F
  finrank_log_le_fld_2 : Real.log |(R.abelianHeightsDef_632 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * discrLogAbsDef_6 F
  prop_fld_2160 : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    logHeightFinrankDef_2 (∏ j, R.part j ^ k j) ≤ logHeightFinrankDef_2 (R.value_2 G) + (r : ℝ) ^ 4 * discrLogAbsDef_6 F
  ideal_le_fld : (1 - 2 / (r : ℝ)) * logNorm (R.value_2 G) - idealNormIdealLogDef_2 (Ideal.span {R.value_2 G}) ≤ logNorm R.wittSubspaceDef_534
  radical : idealNormIdealLogDef_2 (Ideal.span {R.value_2 G}) ≤
    Module.finrank ℚ F * IsPrimeSpectrumIdealNormIdealLtPred10 q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  log_abs_le_fld : Real.log |(R.val_fld_4300 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + abelianHeightsDef_740 (Module.finrank ℚ F) * discrLogAbsDef_6 F
  finrank_le_fld_4 : logHeightFinrankDef_2 R.wittSubspaceDef_140 ≤ Module.finrank ℚ F * logHeightFinrankDef_2 R.den + abelianHeightsDef_740 (Module.finrank ℚ F) * discrLogAbsDef_6 F

def IsCardAbsSumLePred2 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : CoreArithmeticNs2806 r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.value_2 G * R.zeta ^ r, R.zeta, R.IsCombinatoricsGraphLtPred14, R.num ^ K' * R.wittSubspaceDef_534, R.wittSubspaceDef_140,
    R.wittSubspaceDef_288] R.part

def mvpolyPolyDef_34 (R : WittSubspaceNs1016 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := coeffSumDef_4 (R.sum_eq_lem_32 G) 0 1 * R.sumDef_122

end WittSubspaceNs1016

end Arithmetic2.WittSubspaceNs82
