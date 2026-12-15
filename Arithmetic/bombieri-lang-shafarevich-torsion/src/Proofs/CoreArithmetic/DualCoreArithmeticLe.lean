module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open scoped NNReal ENNReal

public theorem core_arithmetic_le_lem_6520 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} {s : ArtinGaloisDefsNs6} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t) : (t : ℝ≥0∞) ≤ artinGaloisDef_1520 s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t => (t : ℝ≥0∞)) h)

public theorem core_arithmetic_eq_lem_15808 : IsCoreArithmeticEqPred1740 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (core_arithmetic_le_lem_6520 hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end Arithmetic2.AbelianHeights.Dual
