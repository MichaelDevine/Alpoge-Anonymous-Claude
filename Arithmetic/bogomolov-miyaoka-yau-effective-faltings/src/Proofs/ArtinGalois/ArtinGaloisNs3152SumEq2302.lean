import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem sum_eq_lem_2302 : IsArtinGaloisEqPred1660 := by
  intro h_card_hyp_78 hL hP hG L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  have e : ∑ i, (2 * (genus L (S.K i) : ℤ) - 2) = 2 * ∑ i, (genus L (S.K i) : ℤ) - 2 * S.n := by
    simp [Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  have lc := hL L Ω F b S V hb hV X B f
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨R, h0, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f β hT hβ
    have h3 := hG L Ω F b S V hb hV f R hT.full hR
    refine (lc β hT hβ).2 (not_lt.1 fun h => ?_)
    have := Finset.sum_lt_sum (fun γ hγ => (lc γ hT (hR.1 γ hγ)).1) ⟨β, h0, h⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    omega
  · obtain ⟨i⟩ := S.pos
    obtain ⟨P, hP', -⟩ := ((h_card_hyp_78 L Ω F b S V hb hV f hT.full).fibre 0).2 i
    obtain ⟨R, -, hR, h1, h2⟩ := hP L Ω F b S V hb hV X B f _ hT hP'
    have := Finset.sum_le_sum fun γ hγ => (lc γ hT (hR.1 γ hγ)).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    exact ⟨R, hR, by omega⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
