import Proofs.CoreArithmetic.AllDegreesFormFinrankCardLe
import Proofs.WittSubspace.AllDegreesFormWittSubspaceEqPart2
import Proofs.ArtinGalois.AllDegreesFormPadicDiscrLe

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

theorem core_arithmetic_eq_lem_7698 : IsWittSubspaceEqPred392 := fun prime lift _ _ _ =>
  ⟨fun P s => finrank_card_le_of_prime_lem P s, fun P => padic_val_discr_le_of_prime_lem lift P,
    fun P a s ha hs => padic_val_card_le_of_prime_lem_2 prime P a s ha hs⟩

end Arithmetic2.AllDegreesForm
