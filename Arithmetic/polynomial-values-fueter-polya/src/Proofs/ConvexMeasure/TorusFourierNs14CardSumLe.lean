module
public import Proofs.TorusFourier.TorusFourierNs14CubicVinogradovTorus
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14
open MeasureTheory Arithmetic2.V.EffectiveForm

def IsCardSumLePred (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def IsNormSumIntegralLePred (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def CoreArithmeticNs1958 : Prop := ∀ K : ℕ → ℕ, IsCardSumLePred K → IsTorusFourierLePred fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def TorusFourierNs26 : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖cubicVinogradovTorusSum (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def PolynomialRingsNs2136 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def ConvexMeasureNs1972 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsCardSumLePred G → IsNormSumIntegralLePred G'

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
