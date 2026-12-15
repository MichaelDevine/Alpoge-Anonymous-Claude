import Proofs.PolynomialRings.CoreArithmeticNs2162Value2
import Proofs.WittSubspace.SchemesCurvesNs8CoreArithmeticLe
import Proofs.CoreArithmetic.ConePolynomialRings920

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162
open V V.EffectiveForm SchemesCurvesNs8 PolynomialRingsNs966

theorem core_arithmetic_eq_lem_11010 (abs_le_lem_2052 : IsPolynomialRingsLePred114) (core_arithmetic_eq_lem_21702 : ArtinGaloisNs2940) : CoreArithmeticNs3494 (jump^[13] (ack 4)^[5]) PairHeightWith := by
  have h := core_arithmetic_eq_lem_2276.abs_le_lem_2052 10
  have height := Cone.core_arithmetic_prop_lem_2514 PolynomialRingsNs966.core_arithmetic_prop_lem_2590 Cone.core_arithmetic_prop_lem_2590 core_arithmetic_eq_lem_2276 Cone.core_arithmetic_le_lem_6160
    SharpForm.core_arithmetic_eq_lem_7970.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize jump^[10] (ack 4)^[5] = G at h height
  exact fun _ le => witt_subspace_prop_lem_888 MatrixLinearNs110.artin_galois_eq_lem_5076 core_arithmetic_eq_lem_21702
    ⟨h.jump.jump, fun s => (h.jump.jump.core_arithmetic_le_lem_926 (i := 1) (by norm_num) s).trans (le s)⟩ (abs_le_lem_2052 G h height)

theorem core_arithmetic_le_lem_956 (s : ℕ) : jump^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (abs_le_lem_224 (fun _ => le_rfl) 14 s).trans (abs_le_lem_322 18 5 s)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162
