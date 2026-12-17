module

public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.NumberField.NumberFieldIdealPrime6
public import Proofs.NumberField.NumberFieldPlaceFinrank80
public import Proofs.NumberField.NumberFieldIdealPrime5

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology NumberField


theorem complex_deriv_lt_of_number_field_lem (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (numberFieldIdealCardDef K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, idealPrimeComplexDef K P.1 w,
    ideal_complex_lt_lem_2 K, fun w hw ↦ ?_⟩
  rw [← ideal_complex_ne_lem_5 K hw, ← ideal_complex_ne_lem_6 K hw,
    ← (ideal_ne_of_complex_lem_2 K hw).tsum_add (ideal_ne_of_complex_lem_4 K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [idealPrimeComplexDef, aux_sym_9891]
  ring

end aux_sym_9833
