import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open _root_.NumberField Module
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

structure PolynomialRingsNs1704 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  matrixLinearDef_96 : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  IsSubmoduleAbsExistsPred82 : Fin (r ^ 2 + 1) → 𝓞 F
  sum_le_lem_288 : ℤ
  nb : ℤ
  core_arithmetic_le_lem_4224 : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  polynomialRingsDef_692 : ℤ
  artin_galois_le_lem_2234 : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  matrix_linear_eq_lem_13958 : (sum_le_lem_288 : 𝓞 F) * a = (∏ j, matrixLinearDef_96 j ^ ex r j) * a₂
  artin_galois_le_lem_2990 : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  mvpoly_poly_eq_lem_1066 : (core_arithmetic_le_lem_4224 : 𝓞 F) * c = (∏ j, IsSubmoduleAbsExistsPred82 j ^ ex r j) * c₂
  eα : ζ * α = polynomialRingsDef_692
  eβ : ξ * β = artin_galois_le_lem_2234
  core_arithmetic_le_lem_5014 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : sum_le_lem_288 ≠ 0 ∧ nb ≠ 0 ∧ core_arithmetic_le_lem_4224 ≠ 0 ∧ polynomialRingsDef_692 ≠ 0 ∧ artin_galois_le_lem_2234 ≠ 0 ∧ M₀ ≠ 0

namespace PolynomialRingsNs1704

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1704 F r)

def polynomialRingsDef_472 : ℤ := R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224

def tensorLiouvilleDef_6 : ℤ := R.M₀ * R.polynomialRingsDef_472

def prodDef_84 : 𝓞 F := ∏ j, R.matrixLinearDef_96 j ^ ex r j

def artin_galois_prop_lem_472 : 𝓞 F := ∏ j, R.ub j ^ ex r j

def prodDef : 𝓞 F := ∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j

def polynomialRingsDef_1006 : 𝓞 F := R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.a₂

def polynomialRingsDef_1100 : 𝓞 F := R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.b₂

def polynomialRingsDef_810 : 𝓞 F := (R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb * R.c₂

def polynomialRingsDef_874 : 𝓞 F := (R.s₀ + R.t₀) * R.polynomialRingsDef_1006

def polynomialRingsDef_514 : 𝓞 F := R.t₀ * R.polynomialRingsDef_1100

def prodDef_128 : 𝓞 F :=
  (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))

private theorem polynomial_rings_eq_lem_4438 :
    (R.polynomialRingsDef_472 : 𝓞 F) = (R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 := by
  push_cast [polynomialRingsDef_472]; ring

private theorem polynomial_rings_eq_lem_4410 :
    R.α ^ r * (R.prodDef_84 * R.polynomialRingsDef_1006) = R.polynomialRingsDef_472 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.polynomialRingsDef_692 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = R.prodDef_84 * R.a₂ := R.matrix_linear_eq_lem_13958
  rw [polynomial_rings_eq_lem_4438, polynomialRingsDef_1006]
  linear_combination (R.prodDef_84 * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.a₂) * hz -
    ((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224) * matrix_linear_eq_lem_13958

private theorem polynomial_rings_eq_lem_3430 :
    R.β ^ r * (R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100) = R.polynomialRingsDef_472 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = R.artin_galois_prop_lem_472 * R.b₂ := R.artin_galois_le_lem_2990
  rw [polynomial_rings_eq_lem_4438, polynomialRingsDef_1100]
  linear_combination (R.artin_galois_prop_lem_472 * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.b₂) * hx -
    ((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224) * artin_galois_le_lem_2990

private theorem polynomial_rings_eq_lem_2160 : R.prodDef * R.polynomialRingsDef_810 = R.polynomialRingsDef_472 * R.c := by
  have mvpoly_poly_eq_lem_1066 : (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c = R.prodDef * R.c₂ := R.mvpoly_poly_eq_lem_1066
  rw [polynomial_rings_eq_lem_4438, polynomialRingsDef_810]
  linear_combination -((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb) * mvpoly_poly_eq_lem_1066

end PolynomialRingsNs1704

def mvpolyPolyDef_268 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1704 F r) : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.tensorLiouvilleDef_6 : 𝓞 F) * R.prodDef_84 * R.polynomialRingsDef_1006,
      (R.tensorLiouvilleDef_6 : 𝓞 F) * R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100, (R.tensorLiouvilleDef_6 : 𝓞 F) * R.polynomialRingsDef_472 * R.a,
      (R.tensorLiouvilleDef_6 : 𝓞 F) * R.polynomialRingsDef_472 * (R.c - R.a), (R.tensorLiouvilleDef_6 : 𝓞 F) * R.polynomialRingsDef_472 * R.c,
      (R.tensorLiouvilleDef_6 : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.prodDef_128] i
  | Sum.inr (Sum.inl i) => ![R.polynomialRingsDef_514 * R.polynomialRingsDef_810, R.polynomialRingsDef_874 * R.polynomialRingsDef_810,
      R.polynomialRingsDef_514 * R.polynomialRingsDef_1006 - R.polynomialRingsDef_874 * R.polynomialRingsDef_1100] i
  | Sum.inr (Sum.inr vj) => ![R.matrixLinearDef_96, R.ub, R.IsSubmoduleAbsExistsPred82] vj.1 vj.2

theorem mvpoly_poly_eq_zero_lem_152 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1704 F r)
    (i : Fin 7) : MvPolynomial.aeval (mvpolyPolyDef_268 R) (Arithmetic2.WittSubspaceNs70.rel r i) = 0 := by
  have hμ : (R.tensorLiouvilleDef_6 : 𝓞 F) = R.M₀ * R.polynomialRingsDef_472 := by push_cast [PolynomialRingsNs1704.tensorLiouvilleDef_6]; rfl
  have hA := R.polynomial_rings_eq_lem_4410
  have hB := R.polynomial_rings_eq_lem_3430
  have hC := R.polynomial_rings_eq_lem_2160
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.core_arithmetic_le_lem_5014
  fin_cases i <;>
    simp [Arithmetic2.WittSubspaceNs70.rel, Arithmetic2.WittSubspaceNs70.tensorPower, Arithmetic2.WittSubspaceNs70.wittSubspaceDef_534, mvpolyPolyDef_268, PolynomialRingsNs1704.prodDef_128,
        Fin.prod_univ_three,
      PolynomialRingsNs1704.polynomialRingsDef_874, PolynomialRingsNs1704.polynomialRingsDef_514, ← PolynomialRingsNs1704.prodDef_84.eq_1,
      ← PolynomialRingsNs1704.artin_galois_prop_lem_472.eq_1, ← PolynomialRingsNs1704.prodDef.eq_1]
  · linear_combination (R.prodDef_84 * R.polynomialRingsDef_1006) * hμ - (R.prodDef_84 * R.polynomialRingsDef_1006 * R.polynomialRingsDef_472) * hM -
      (R.prodDef_84 * ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006)) * hC +
      (R.prodDef_84 * ((R.s₀ + R.t₀) * R.polynomialRingsDef_1006) - R.prodDef_84 * R.t₀ * R.polynomialRingsDef_1006) * hB
  · linear_combination (R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100) * hμ - (R.artin_galois_prop_lem_472 * R.polynomialRingsDef_1100 * R.polynomialRingsDef_472) * hM -
      (R.artin_galois_prop_lem_472 * R.t₀ * R.polynomialRingsDef_1100) * hC +
      (R.artin_galois_prop_lem_472 * R.t₀ * R.polynomialRingsDef_1100 - R.artin_galois_prop_lem_472 * (R.s₀ + R.t₀) * R.polynomialRingsDef_1100) * hA
  · linear_combination -(R.tensorLiouvilleDef_6 : 𝓞 F) * hA
  · linear_combination -(R.tensorLiouvilleDef_6 : 𝓞 F) * hB
  · ring
  · linear_combination (R.tensorLiouvilleDef_6 : 𝓞 F) * hμ - (R.tensorLiouvilleDef_6 * R.polynomialRingsDef_472 : 𝓞 F) * hM

def IsIdealFinrankLogLePred {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (∏ j, u j ^ k j) ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - idealNormIdealLogDef_6 (Ideal.span {y}) ≤
      logNorm (∏ j, u j ^ (ex r j - 1))

def IsFinrankLogAbsLePred {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y /
      finrank ℚ F + r * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
    Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 α ≤ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y / r + finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

structure PolynomialRingsNs1704.CoreArithmeticNs190 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1704 F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  complexAnalyticDef_134 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.c ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  poly_prop_of_coeff_lem_4 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.a ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (3 * finrank ℚ F + 1)
  matrix_det_ne_zero_of_lin_indep_lem_4 : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (R.c - R.a) ≤ AbcStatement.ht X + Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + (3 * finrank ℚ F + 1) + 1
  core_arithmetic_le_lem_4224 : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  sum_mem_of_ideal_lem_10 : idealNormIdealLogDef_6 (Ideal.span {R.a}) + idealNormIdealLogDef_6 (Ideal.span {R.c - R.a}) +
          idealNormIdealLogDef_6 (Ideal.span {R.c}) ≤ finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F *
              Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F)
  polynomialRingsDef_692 : IsIdealFinrankLogLePred r R.matrixLinearDef_96 R.sum_le_lem_288 R.a
  artin_galois_le_lem_2234 : IsIdealFinrankLogLePred r R.ub R.nb (R.c - R.a)
  sc : IsIdealFinrankLogLePred r R.IsSubmoduleAbsExistsPred82 R.core_arithmetic_le_lem_4224 R.c
  val_fld_3494 : IsFinrankLogAbsLePred r R.ζ R.α R.polynomialRingsDef_692 R.a
  val_fld_3656 : IsFinrankLogAbsLePred r R.ξ R.β R.artin_galois_le_lem_2234 (R.c - R.a)
  ideal_norm_ideal_le_fld_2 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          abelianHeightsDef_740 (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  finrank_le_fld : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.s₀ ≤ finrank ℚ F * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 R.c + abelianHeightsDef_740 (finrank ℚ F) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
          F

end ExplicitBounds.WittSubspaceComplexNs
