module

public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ZetaLSeries.AnalyticZeroFreeIdealEq130
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealPrimeIdeal
public import Proofs.CoreArithmetic.AnalyticZeroFreeIdealPrimeIdeal

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology NumberField


theorem dedekind_zeta_prime_lt_of_diff_on_diff_lem (K : Type*) [Field K] [NumberField K] :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      dedekindZeta K w =
        Complex.exp (∑' p : Nat.Primes, (idealNormIdealPrimeDef K p : ℂ) * (p : ℂ) ^ (-w) + h w) := by
  refine ⟨fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, IsIdealPrimeIdealNePred K P.1 w,
    ideal_diff_on_diff_ne_lem K, fun w hw ↦ ?_⟩
  rw [← dedekind_zeta_ideal_prime_ne_lem K hw, ← prime_prop_of_ideal_lem_18 K hw,
    ← (ideal_prime_ne_lem_14 K hw).tsum_add (ideal_prime_ne_lem_20 K (by linarith))]
  congr 1
  refine tsum_congr fun P ↦ ?_
  simp only [IsIdealPrimeIdealNePred, IsIdealPrimeIdealNePred2]
  ring

end AnalyticZeroFree
