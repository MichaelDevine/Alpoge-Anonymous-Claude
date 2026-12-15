import Proofs.WittSubspace.FLogNorm

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

structure PolynomialRingsNs1980 (F : Type) [Field F] [NumberField F] (r : ℕ) where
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

namespace PolynomialRingsNs1980
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1980 F r)
def M₁ : ℤ := R.polynomialRingsDef_692 ^ r * R.artin_galois_le_lem_2234 ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.matrixLinearDef_96 j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.IsSubmoduleAbsExistsPred82 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.b₂
def c₁ : 𝓞 F := (R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.matrixLinearDef_96 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.IsSubmoduleAbsExistsPred82 j ^ (ex r j - 1))
end PolynomialRingsNs1980

def mvpolyPolyDef_268 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1980 F r) : ArtinGaloisFramesNs r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.matrixLinearDef_96, R.ub, R.IsSubmoduleAbsExistsPred82] vj.1 vj.2

def IsIdealFinrankLogLePred {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * discrLogAbsDef_6 F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → logHeightFinrankDef_2 (∏ j, u j ^ k j) ≤ logHeightFinrankDef_2 y + (r : ℝ) ^ 4 * discrLogAbsDef_6 F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - idealNormIdealLogDef_2 (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))

def IsFinrankLogAbsLePred {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * discrLogAbsDef_6 F ∧ logHeightFinrankDef_2 (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 α ≤ logHeightFinrankDef_2 y / r + finrank ℚ F * discrLogAbsDef_6 F

structure IdealNormIdealLogStruct {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1980 F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  complexAnalyticDef_134 : logHeightFinrankDef_2 R.c ≤ AbcStatement.ht X + discrLogAbsDef_6 F
  poly_prop_of_coeff_lem_4 : logHeightFinrankDef_2 R.a ≤ AbcStatement.ht X + discrLogAbsDef_6 F + (3 * finrank ℚ F + 1)
  matrix_det_ne_zero_of_lin_indep_lem_4 : logHeightFinrankDef_2 (R.c - R.a) ≤ AbcStatement.ht X + discrLogAbsDef_6 F + (3 * finrank ℚ F + 1) + 1
  core_arithmetic_le_lem_4224 : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * discrLogAbsDef_6 F
  sum_mem_of_ideal_lem_10 : idealNormIdealLogDef_2 (Ideal.span {R.a}) + idealNormIdealLogDef_2 (Ideal.span {R.c - R.a}) + idealNormIdealLogDef_2 (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F * discrLogAbsDef_6 F)
  polynomialRingsDef_692 : IsIdealFinrankLogLePred r R.matrixLinearDef_96 R.sum_le_lem_288 R.a
  artin_galois_le_lem_2234 : IsIdealFinrankLogLePred r R.ub R.nb (R.c - R.a)
  sc : IsIdealFinrankLogLePred r R.IsSubmoduleAbsExistsPred82 R.core_arithmetic_le_lem_4224 R.c
  val_fld_3494 : IsFinrankLogAbsLePred r R.ζ R.α R.polynomialRingsDef_692 R.a
  val_fld_3656 : IsFinrankLogAbsLePred r R.ξ R.β R.artin_galois_le_lem_2234 (R.c - R.a)
  ideal_norm_ideal_le_fld_2 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F
  finrank_le_fld : logHeightFinrankDef_2 R.s₀ ≤ finrank ℚ F * logHeightFinrankDef_2 R.c + abelianHeightsDef_740 (finrank ℚ F) * discrLogAbsDef_6 F

def MvpolyPolyCoeffStruct30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : PolynomialRingsNs1980 F r, IdealNormIdealLogStruct R X

def PolynomialRingsNs1880 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : PolynomialRingsNs1980 F r) (i : Fin 7),
  aeval (mvpolyPolyDef_268 R) (rel r i) = 0

def FinrankStruct90 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : PolynomialRingsNs1980 F r),
  IdealNormIdealLogStruct R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F ≤ AbcStatement.ht X →
  MatrixLinearNs1232 (finrank ℚ F) r δ (AbcStatement.ht X) (wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) (mvpolyPolyDef_268 R)

def FinrankStruct44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : PolynomialRingsNs1980 F r),
  IdealNormIdealLogStruct R X → (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F ≤ AbcStatement.ht X →
  (∀ x, logHeightFinrankDef_2 (mvpolyPolyDef_268 R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
  (∀ x ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.a, ArtinGaloisFramesNs.b, ArtinGaloisFramesNs.c} : Set (ArtinGaloisFramesNs r)), logHeightFinrankDef_2 (mvpolyPolyDef_268 R x) ≤ AbcStatement.ht X + wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) ∧
  (logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.polynomial_rings_exists_lem_10) ≤ AbcStatement.ht X / r + wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.artinGaloisDef_44) ≤ AbcStatement.ht X / r + wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) ∧
  logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.m) ≤ wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F

def FinrankStruct18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : PolynomialRingsNs1980 F r),
  IdealNormIdealLogStruct R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (wittSubspaceDef_370 (finrank ℚ F) r : ℝ) * discrLogAbsDef_6 F ≤ AbcStatement.ht X →
  mvpolyPolyDef_268 R ArtinGaloisFramesNs.c ≠ 0 ∧ mvpolyPolyDef_268 R ArtinGaloisFramesNs.m ≠ 0 ∧
  finrank ℚ F * (AbcStatement.ht X - wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) ≤ artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.c)) ∧
  finrank ℚ F * (logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20) + logHeightFinrankDef_2 (mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) + AbcStatement.ht X * (δ - 6 / r) - wittSubspaceDef_370 (finrank ℚ F) r * discrLogAbsDef_6 F) ≤
    artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred)) ∧
  artinGaloisDef (Algebra.norm ℤ (mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred)) ≤ 10 * finrank ℚ F * AbcStatement.ht X

def IsWittSubspaceEqPred254 : Prop := InfPlaceIdealNormIdealStruct4 → IsCoprimeSeparableNatDegExistsPred → MatrixLinearNs30 → FinrankLogAbsStruct → IdealNormIdealFinrankStruct → MvpolyPolyCoeffStruct30
def IsWittSubspaceEqPred732 : Prop := IsMvpolyPolyLePred26 → FinrankStruct44
def IsWittSubspaceEqPred1582 : Prop := IsMvpolyPolyLePred26 → FinrankStruct18

end Arithmetic2.F
