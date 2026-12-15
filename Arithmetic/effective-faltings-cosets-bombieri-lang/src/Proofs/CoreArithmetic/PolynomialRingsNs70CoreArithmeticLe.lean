import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open Arithmetic2.AbelianHeightsStateNs

private theorem core_arithmetic_le_lem_2240 (e : ℕ → ℕ) (n : ℕ) : n ≤ submodule_mem_lem_284 e n := by
  unfold submodule_mem_lem_284
  omega

private theorem mvpoly_poly_abs_le_lem_32 (e : ℕ → ℕ) (U j : ℕ) : abelianHeightsDef_772 e U j ≤ abelianHeightsDef_772 e U (j + 1) := by
  unfold abelianHeightsDef_772
  rw [Function.iterate_succ_apply']
  exact core_arithmetic_le_lem_2240 e _

private theorem mono_le_lem_82 (e : ℕ → ℕ) (U : ℕ) : Monotone (abelianHeightsDef_772 e U) :=
  monotone_nat_of_le_succ (mvpoly_poly_abs_le_lem_32 e U)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_582 (e : ℕ → ℕ) (U j : ℕ) : U ≤ abelianHeightsDef_772 e U j := by
  have h := mono_le_lem_82 e U (Nat.zero_le j)
  simpa [abelianHeightsDef_772] using h

private theorem core_arithmetic_le_lem_5654 {a b : ℕ} (h : a ≤ b) : abelianHeightsDef_638 a ≤ abelianHeightsDef_638 b := by
  unfold abelianHeightsDef_638
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem core_arithmetic_le_lem_76 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ abelianHeightsDef_302 n) :
    B (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) d ≤ lift e B n d := by
  unfold lift abelianHeightsDef_348
  exact Finset.le_sup (f := fun j => B (abelianHeightsDef_772 e (abelianHeightsDef_302 n) j) d) (Finset.mem_range.2 (by omega))

private theorem core_arithmetic_le_lem_886 (n : ℕ) : n + 3 ≤ abelianHeightsDef_302 n := by
  unfold abelianHeightsDef_302
  omega

theorem core_arithmetic_le_lem_840 : CoreArithmeticNs2504 :=
  ⟨polynomial_rings_prop_of_mvpoly_poly_lem_582, fun e U _ _ h => mono_le_lem_82 e U h, fun _ _ h => core_arithmetic_le_lem_5654 h, core_arithmetic_le_lem_76,
    core_arithmetic_le_lem_886⟩

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
