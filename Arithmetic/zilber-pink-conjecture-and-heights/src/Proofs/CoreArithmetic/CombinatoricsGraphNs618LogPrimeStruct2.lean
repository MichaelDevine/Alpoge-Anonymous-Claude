module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureLePart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogExpExistsPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe420
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart17

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

structure LogPrimeStruct2 (c c' IsSumEqPred54 cH m : ℕ) where
  sc : CoreArithmeticNs3364
  sc₁ : CoreArithmeticNs3364
  g : CoreArithmeticNs2422
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  val_fld_2632 : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  prop_fld_1218 : c' ≤ m
  prop_fld_1668 : 2 ≤ ℓ
  artin_galois_le_lem_1012 : sc.Y ≤ 4 * sc.lo
  val_fld_244 : ConvexMeasureNs326 c' sc g
  log_sqrt_le_fld : Real.log sc.Y ≤ ℓ
  prop_fld_1780 : ℓ ≤ m
  prop_fld_852 : ℓ ^ c ≤ m
  prop_fld_1322 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  prop_fld_1096 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  exp_le_fld_14 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  prop_fld_304 : (m : ℝ) ^ c' ≤ sc.T
  prop_fld_550 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  log_le_fld_26 : k * Real.log q₀ ≤ m * ℓ ^ 2
  prop_fld_1134 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + val_fld_2632 + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + val_fld_2632 + b)
  val_fld_6252 : ConvexMeasureNs326 IsSumEqPred54 sc g
  prop_fld_2394 : (q₀ : ℝ) ≤ sc.T
  core_arithmetic_ne_lem_180 : g.K ≤ 2 * L
  exp_le_fld_16 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  prop_fld_530 : (g.β * sc.T) ^ IsSumEqPred54 ≤ (q₀ : ℝ) ^ b
  prop_fld_1902 : sc.Y * (g.β * sc.T) ^ IsSumEqPred54 ≤ (q₀ : ℝ) ^ val_fld_2632
  artin_galois_le_lem_1336 : 2 * m + val_fld_2632 + b ≤ k
  log_le_fld_88 : k * Real.log q₀ ≤ sc.T
  prop_fld_220 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (IsSumEqPred54 * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  witt_subspace_le_lem_648 : (m : ℝ) ^ (c' * IsSumEqPred54) ≤ g.β
  sum_prop_of_mvpoly_poly_lem_4 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  prop_fld_362 : sc.T ≤ T'
  prop_fld_1946 : T'⁻¹ ≤ sc.e
  val_fld_5444 : ArtinGaloisNs1314 cH sc g T'
  prop_fld_1576 : (g.β * T') ^ cH ≤ sc.G
  prop_fld_310 : sc.τ ≤ (T' ^ cH)⁻¹
  prop_fld_836 : g.β⁻¹ ≤ sc.τ
  prop_fld_1104 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  prop_fld_828 : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ val_fld_2632
  schemes_curves_le_lem_160 : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  log_le_fld_62 : Real.log q₀ ≤ L * g.η + 3 / m
  prop_fld_276 : g.η ≤ (m : ℝ)⁻¹
  log_le_fld_82 : ((val_fld_2632 + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  log_abs_le_lem_82 : Real.log sc.T ≤ ℓ
  exp_le_fld_6 : 2 ≤ Real.exp (L * g.η)
  prop_fld_1268 : 8 * c * m ≤ sc.T

end AnalyticZeroFree
