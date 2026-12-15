import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_10404 : IsArtinGaloisEqPred664 := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.convexMeasureDef_14.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
