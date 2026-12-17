import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.NumberField.NumberFieldPlaceComplexEq2

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surjective_of_complex_card_lem {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := AuxNs288.AuxNs3766.aux_sym_28.aux_lem_27889
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := AuxNs288.AuxNs3766.aux_sym_28.complex_card_eq_lem_2
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := AuxNs288.AuxNs3766.aux_sym_28.complex_card_eq_lem_2
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end AuxNs288.AuxNs3937.AuxNs1215
