module
public import Proofs.Measure.MeasureIntegralComplex14
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261
open MeasureTheory aux_sym_5167.V.aux_sym_7037

def finsetCardSumDef_2 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ (a b : ℤ) (T : Finset (Fin 4 → ℤ)),
  (∀ x ∈ T, (∀ i, (N : ℤ) ≤ x i ∧ x i ≤ 2 * N) ∧ ∑ i, x i = a ∧ ∑ i, x i ^ 3 = b) →
    (T.card : ℝ) ≤ K n * (N : ℝ) ^ (1 / (n + 1) : ℝ)

def integralComplexNormDef_7 (K : ℕ → ℕ) : Prop := ∀ n N : ℕ, 0 < N → ∀ a : ℤ → ℂ,
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 ≤
      K n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖a k‖ ^ 2) ^ 4

def AuxNs3330 : Prop := ∀ K : ℕ → ℕ, finsetCardSumDef_2 K → finsetDef_54 fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def AuxNs6471 : Prop := ∀ (N : ℕ) (a : ℤ → ℂ),
  ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    a k * Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t))‖ ^ 8 =
      ∫ t, ‖complexFinsetSumDef_2 (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8

def AuxNs6359 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ,
  (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) ≤ G' n

def AuxNs6142 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → finsetCardSumDef_2 G → integralComplexNormDef_7 G'

end aux_sym_5167.AuxNs6785.AuxNs3261
