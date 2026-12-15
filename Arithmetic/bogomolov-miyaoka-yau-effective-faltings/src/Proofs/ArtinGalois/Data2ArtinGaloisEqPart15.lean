import Proofs.ArtinGalois.Data2ArtinGaloisNe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_8956 : IsArtinGaloisEqPred936 := by
  intro cl L Ω _ _ _ t hB
  have := hB.char
  have := hB.alg
  have : CharZero L⟮t⟯ := algebraRat.charZero _
  obtain ⟨A, h1, h2⟩ := cl.val_fld_4538 L L⟮t⟯ (AdjoinSimple.gen L t)
    (fun h => hB.trans (by simpa using h.algebraMap (A := Ω)))
    (lift_injective _ (by rw [lift_adjoin_simple, IntermediateField.lift_top]; rfl)) 0 1
  obtain ⟨d, hd, -⟩ := cl.val_fld_6060 L⟮t⟯ Ω A
  refine ⟨d, by simpa [h2] using hd (AdjoinSimple.gen L t), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, h1]
  simp

end Arithmetic2.Parshin.Data2
