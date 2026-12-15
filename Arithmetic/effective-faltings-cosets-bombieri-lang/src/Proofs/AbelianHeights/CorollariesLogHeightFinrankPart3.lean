module
public import Proofs.ArtinGalois.CorollariesFinrankExistsPred32
public import Proofs.WittSubspace.Subspace2ExtensionInfPlaceProd

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Height Module

private theorem log_height_finrank_eq_lem_76 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have abelianHeightsDef_556 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← abelianHeightsDef_556, Arithmetic2.Roth.Subspace2.finrank_eq_lem_234, Real.log_pow]

theorem abelian_heights_eq_lem_1534 : ArtinGaloisStruct132 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, log_height_finrank_eq_lem_76, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end Corollaries
