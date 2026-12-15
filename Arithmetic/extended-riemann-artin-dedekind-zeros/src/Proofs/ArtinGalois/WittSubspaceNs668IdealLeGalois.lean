import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.CoreArithmeticNs640PrimeSpectrumIdeal

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem ideal_le_of_galois_lem {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 3 ≤ n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (c : ZetaLSeriesNs6 K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K L p ∧ c.toFun p = ψ (ArtinGaloisNs1706.convexMeasureDef_12 K L p) := by
  obtain ⟨L, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, hab, ψ, a, ha, -, h⟩ :=
    Deduction.WittSubspaceNs668.CoreArithmeticNs640.GaloisIdealIdealStruct hn hζ c hc ∅ (by simp)
  exact ⟨L, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, hab, ψ, a, ha, h⟩

end

end Deduction.WittSubspaceNs668
