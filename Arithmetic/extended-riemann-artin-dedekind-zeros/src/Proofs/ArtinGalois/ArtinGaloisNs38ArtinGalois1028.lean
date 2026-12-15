module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice
public import Proofs.ConvexMeasure.ArtinGaloisNs38ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1028 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    IsExpCardLePred (slice D Θ (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η m =
      IsExpCardLePred (slice D Θ (artinGaloisDef_1022 (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (artinGaloisDef_1022 (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (artinGaloisDef_1022 (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, convex_measure_prop_lem_1768 f hh η r β i j μ]
  rw [e, convex_measure_eq_lem_2342 _ hh]

end ArtinDedekindLSeries.ArtinGaloisNs38
