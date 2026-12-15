import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.WittSubspace.DeductionCombinatoricsGraphExists

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surj_prop_of_inj_card_lem {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := Deduction.ArtinGaloisNs1706.WittSubspaceNs4.core_arithmetic_eq_lem_21582
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := Deduction.ArtinGaloisNs1706.WittSubspaceNs4.card_eq_lem_150
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := Deduction.ArtinGaloisNs1706.WittSubspaceNs4.card_eq_lem_150
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
