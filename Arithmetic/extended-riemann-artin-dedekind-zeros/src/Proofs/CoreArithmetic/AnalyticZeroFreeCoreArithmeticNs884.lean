module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

structure CoreArithmeticNs884 where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  artin_galois_le_lem_2964 : 1 ≤ b
  prop_fld_338 : 2 * b * n ≤ b₁
  prop_fld_2184 : b₁ + 2 * b * n + b ≤ b₀
  prop_fld_350 : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → towerBound → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : towerBound → ZMod ((q₀ : ℕ) ^ b₀)
  R : towerBound → ZMod ((q₀ : ℕ) ^ b₁)
  CoreArithmeticNs286 : ℕ → towerBound → ZMod ((q₀ : ℕ) ^ b₁)
  MatrixLinearNs332 : ℕ → towerBound → ZMod ((q₀ : ℕ) ^ b₀)
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (CoreArithmeticNs286 j ω, MatrixLinearNs332 j ω))

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev CoreArithmeticNs3984 (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def absDef_414 : ℕ → towerBound → ℤ
  | 0 => core_arithmetic_iff_lem_206 L.Z
  | j + 1 => fun ω => (((core_arithmetic_iff_lem_206 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * absDef_414 j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def matrix_linear_mem_of_mvpoly_poly_lem_134 (k : ℕ) : towerBound → ℤ := L.absDef_414 (L.n - k)

def absDef_412 (top : towerBound → ℤ) : ℕ → towerBound → ℤ
  | 0 => top
  | j + 1 => fun ω => (((core_arithmetic_iff_lem_206 (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * absDef_412 top j ω : ℤ) :
      ZMod (L.CoreArithmeticNs3984 (L.n - (j + 1)))).val : ℤ)

def small (top : towerBound → ℤ) (k : ℕ) : towerBound → ℤ := L.absDef_412 top (L.n - k)

def IsCoreArithmeticLtPred26 (k j : ℕ) : towerBound → ℤ := if j < k then core_arithmetic_iff_lem_206 (L.X j) else L.matrix_linear_mem_of_mvpoly_poly_lem_134 j

def coreArithmeticDef_1846 (c : ℤ) : towerBound → ℤ := fun ω => c * core_arithmetic_iff_lem_206 L.R ω

def IsCoreArithmeticLtPred8 (c : ℤ) (k j : ℕ) : towerBound → ℤ :=
  if j < k then core_arithmetic_iff_lem_206 (L.X j) else if j = L.n then core_arithmetic_iff_lem_206 L.R else L.small (L.coreArithmeticDef_1846 c) j

end CoreArithmeticNs884
end AnalyticZeroFree
