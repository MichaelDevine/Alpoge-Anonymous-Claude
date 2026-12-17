import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem aux_lem_17431 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    n ∣ Units.torsionOrder K := by
  have : NeZero n := ⟨hn.ne'⟩
  exact NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ

end

end AuxNs288.AuxNs3937.AuxNs1215
