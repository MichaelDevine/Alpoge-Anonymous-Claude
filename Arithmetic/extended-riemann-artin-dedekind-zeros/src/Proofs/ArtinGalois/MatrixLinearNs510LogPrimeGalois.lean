module

public import Proofs.ZetaLSeries.MatrixLinearNs510GaloisStruct8
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeDiff
public import Proofs.ArtinGalois.AnalyticZeroFreeTendstoLogEq
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq
public import Proofs.ComplexAnalytic.AnalyticZeroFreeDiffOnDiff

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

open NumberField

theorem log_prime_prop_of_galois_diff_on_lem (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ConvexMeasureNs632 (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (idealDiscrPrimeDef L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine complex_analytic_lt_of_diff_on_diff_lem fun δ hδ prop_fld_1140 => ?_
  exact log_prime_prop_of_diff_on_diff_lem_2 (discr_prime_lt_lem L) (artin_galois_eq_lem_9826 L) hδ prop_fld_1140.le
    (h δ hδ prop_fld_1140) c

end AnalyticZeroFree.MatrixLinearNs510
