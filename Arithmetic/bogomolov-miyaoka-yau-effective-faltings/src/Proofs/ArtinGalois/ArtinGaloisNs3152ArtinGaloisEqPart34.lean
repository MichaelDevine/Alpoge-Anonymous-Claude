import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_4526 : IsArtinGaloisEqPred980 := by
  intro hR hE hG hL L Ω F _ _ _ _ _ b hb z hz _
  obtain ⟨w₀, h₀⟩ := hR L Ω F b hb z hz
  obtain ⟨w, hw⟩ := hE Ω⟮z⟯ F w₀
  have h : ArtinGaloisNs1820 b w z := fun c =>
    ⟨(hw (algebraMap Ω _ c)).trans (h₀ c).1, (hw (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h₀ c).2⟩
  have g := hG L Ω F b hb w z h
  obtain ⟨n, v, core_arithmetic_eq_lem_15176, hl⟩ := hL L Ω F b hb Ω⟮z⟯ _ g.1
  exact ⟨n, v, core_arithmetic_eq_lem_15176, fun w' => (g.2.1 w').trans (hl w')⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
