module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_316 (a b x : F) : 0 ≤ logHeightFinrankDef_6 a b x := by
  unfold logHeightFinrankDef_6
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem abelian_heights_eq_lem_138 {u : F} (hu : u ≠ 0) (a b x : F) :
    logHeightFinrankDef_6 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = logHeightFinrankDef_6 a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [logHeightFinrankDef_6, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end Corollaries.Integral
