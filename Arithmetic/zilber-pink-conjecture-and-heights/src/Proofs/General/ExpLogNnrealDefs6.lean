module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Prime.PrimeLogFinset8
public import Proofs.General.ExpLogLe17
public import Proofs.Topology.EventuallyFilterLogLe11
public import Proofs.General.LogLe76

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249

structure ExpLogStruct (c c' aux_sym_9789 cH m : ℕ) where
  sc : AuxStruct286
  sc₁ : AuxStruct286
  g : aux_sym_6503
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  aux_sym_4444 : ℕ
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
  fld_1553 : c' ≤ m
  fld_2106 : 2 ≤ ℓ
  aux_sym_3345 : sc.Y ≤ 4 * sc.lo
  fld_111 : AuxNs1240 c' sc g
  aux_sym_433 : Real.log sc.Y ≤ ℓ
  fld_2246 : ℓ ≤ m
  fld_1123 : ℓ ^ c ≤ m
  fld_1681 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  fld_1398 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  exp_fld_14 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  fld_403 : (m : ℝ) ^ c' ≤ sc.T
  fld_769 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  log_fld_24 : k * Real.log q₀ ≤ m * ℓ ^ 2
  fld_1450 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + aux_sym_4444 + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + aux_sym_4444 + b)
  fld_2764 : AuxNs1240 aux_sym_9789 sc g
  fld_2985 : (q₀ : ℝ) ≤ sc.T
  aux_sym_8480 : g.K ≤ 2 * L
  exp_fld_15 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  fld_723 : (g.β * sc.T) ^ aux_sym_9789 ≤ (q₀ : ℝ) ^ b
  fld_2399 : sc.Y * (g.β * sc.T) ^ aux_sym_9789 ≤ (q₀ : ℝ) ^ aux_sym_4444
  aux_sym_4204 : 2 * m + aux_sym_4444 + b ≤ k
  log_fld_67 : k * Real.log q₀ ≤ sc.T
  fld_282 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (aux_sym_9789 * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  aux_sym_5563 : (m : ℝ) ^ (c' * aux_sym_9789) ≤ g.β
  aux_sym_5031 : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  fld_475 : sc.T ≤ T'
  fld_2441 : T'⁻¹ ≤ sc.e
  fld_2398 : aux_sym_4585 cH sc g T'
  fld_2012 : (g.β * T') ^ cH ≤ sc.G
  fld_409 : sc.τ ≤ (T' ^ cH)⁻¹
  fld_1092 : g.β⁻¹ ≤ sc.τ
  fld_1411 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  fld_1088 : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ aux_sym_4444
  aux_sym_3820 : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  log_fld_48 : Real.log q₀ ≤ L * g.η + 3 / m
  fld_373 : g.η ≤ (m : ℝ)⁻¹
  log_fld_61 : ((aux_sym_4444 + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  aux_sym_4668 : Real.log sc.T ≤ ℓ
  exp_fld_10 : 2 ≤ Real.exp (L * g.η)
  fld_1621 : 8 * c * m ≤ sc.T

end aux_sym_9833
