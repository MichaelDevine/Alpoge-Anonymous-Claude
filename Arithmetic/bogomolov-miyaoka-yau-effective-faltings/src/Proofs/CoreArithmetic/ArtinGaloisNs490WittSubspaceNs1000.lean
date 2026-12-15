import Proofs.WittSubspace.ArtinGaloisNs490FinPlaceDiscr

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

def WittSubspaceNs1000 : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ FinPlaceDiscrFinrankStruct (2 * n + 1 - n.gcd 4) 1 a b B

def ArtinGaloisNs3210 : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ FinPlaceDiscrFinrankStruct g r a b B

end Arithmetic2.MilnorWood.ArtinGaloisNs490
