import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_9348 : IsMatrixLinearEqPred90 := by
  intro IsMatrixLinearExistsPred212 sp matrix_linear_le_lem_368 ta polynomial_rings_eq_lem_2166 polynomial_rings_eq_lem_4466 I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine IsMatrixLinearExistsPred212.transfer I U K φ κ a hφ halg A _ ((matrix_linear_le_lem_368 K A).2 S D.abelian_heights_le_lem_14 hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((polynomial_rings_eq_lem_4466 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := polynomial_rings_eq_lem_2166 S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((IsMatrixLinearExistsPred212.artin_galois_eq_lem_4804 K L Ω t hB i).1 A _ ((matrix_linear_le_lem_368 K A).2 S D.abelian_heights_le_lem_14 hmem).1)

end Arithmetic2.Parshin.Data2
