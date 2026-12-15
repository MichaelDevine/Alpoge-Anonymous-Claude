import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.CombinatoricsGraph.WCoreArithmeticNs158
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1334.W

theorem core_arithmetic_eq_lem_16124 : UniformPoints2.W.IsPrimeSpectrumIdealNormIdealLePred8 := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := val_le_of_deriv_card_lem d Δ m e
  refine ⟨f, S, N, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end UniformPoints2.CoreArithmeticNs1334.W
