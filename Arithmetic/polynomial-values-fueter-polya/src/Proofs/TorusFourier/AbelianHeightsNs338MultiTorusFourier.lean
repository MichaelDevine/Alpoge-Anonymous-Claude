module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
open UnitAddTorus MeasureTheory Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

def multiTorusFourierSum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ coreArithmeticDef_496 d n, a x * mFourier x t

def IsNormIntegralLePred2 (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖multiTorusFourierSum 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * normSumDef_2 4 n a ^ (p / 2)

def TorusFourierNs8 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖multiTorusFourierSum d n a t‖ ^ 4 ≤ derivIntegralDef d n a

def IsMatrixDetNormExistsPred12 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖multiTorusFourierSum d n a t‖ ^ 2 ≤ (coreArithmeticDef_496 d n).card * normSumDef_2 d n a

def CoreArithmeticNs1534 : Prop := ∀ n : ℕ, 1 ≤ n →
  ((coreArithmeticDef_496 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * derivIntegralDef 4 n (fun _ => 1)

def TorusFourierNs10 : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖multiTorusFourierSum d n a t‖ ^ p ≤
    ((coreArithmeticDef_496 d n).card * normSumDef_2 d n a) ^ ((p - 4) / 2) * ∫ t, ‖multiTorusFourierSum d n a t‖ ^ (4 : ℝ)

def CoreArithmeticNs3396 : Prop := ∀ K : ℝ → ℝ, IsCoreArithmeticLePred404 K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def TorusFourierNs24 : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → IsCoreArithmeticLePred404 K → IsNormIntegralLePred2 K

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
