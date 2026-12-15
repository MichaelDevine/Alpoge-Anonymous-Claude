import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_ne_zero_lem_104 : IsArtinGaloisEqPred1508 := by
  intro IsConvexMeasureExistsPred82 hM hA hC hR k F _ _ _ _ a ha
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have ha0 : a ≠ 0 := fun h => coeff_ne_zero_of_val_lem 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply coeff_ne_zero_of_val_lem c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 k F a⁻¹ hinv
  rw [P.artin_galois_eq_lem_9850 hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end Arithmetic2.CoreArithmeticNs3662
