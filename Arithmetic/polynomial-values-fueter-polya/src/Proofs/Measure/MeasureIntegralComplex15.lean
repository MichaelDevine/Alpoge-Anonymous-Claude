module
public import Proofs.Complex.ComplexMod12
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs4048
open UnitAddTorus MeasureTheory aux_sym_5167.AuxNs6785.aux_sym_5642

def sumDef_82 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ finsetDef_77 d n, a x * mFourier x t

def integralComplexNormDef_4 (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖sumDef_82 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * complexNormSumDef_2 4 n a ^ (p / 2)

def AuxNs1414 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖sumDef_82 d n a t‖ ^ 4 ≤ aux_sym_1195 d n a

def complexNormDef_36 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖sumDef_82 d n a t‖ ^ 2 ≤ (finsetDef_77 d n).card * complexNormSumDef_2 d n a

def AuxNs2656 : Prop := ∀ n : ℕ, 1 ≤ n →
  ((finsetDef_77 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * aux_sym_1195 4 n (fun _ => 1)

def AuxNs1959 : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖sumDef_82 d n a t‖ ^ p ≤
    ((finsetDef_77 d n).card * complexNormSumDef_2 d n a) ^ ((p - 4) / 2) * ∫ t, ‖sumDef_82 d n a t‖ ^ (4 : ℝ)

def AuxNs5776 : Prop := ∀ K : ℝ → ℝ, complexDef_512 K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def AuxNs5768 : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → complexDef_512 K → integralComplexNormDef_4 K

end aux_sym_5167.AuxNs6785.AuxNs4048
