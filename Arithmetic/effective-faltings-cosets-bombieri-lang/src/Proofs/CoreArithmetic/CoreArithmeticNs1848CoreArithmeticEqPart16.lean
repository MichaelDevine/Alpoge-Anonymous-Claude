module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
public import Proofs.AbelianHeights.CoreArithmeticNs3310QuotientsWittSubspaceMvpoly

public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs3532

theorem core_arithmetic_eq_lem_17866 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : Lift G (jump^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.core_arithmetic_le_lem_2706 1 6 b)

theorem core_arithmetic_le_lem_5228 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) :
    (jump^[7] G)^[99] b ≤ jump^[8] G b := by
  have h := (hG.abs_le_lem_2052 7).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' jump 7 G]

end CoreArithmeticNs3532

open CoreArithmeticNs3532 in
theorem core_arithmetic_eq_lem_15690 (all : IsCoreArithmeticEqPred2134) : CoreArithmeticNs3532 := by
  intro G hG hc G' hG'
  exact CoreArithmeticNs3310.abelian_heights_eq_lem_2582 (jump^[7] G) G'
    ⟨hG.abs_le_lem_2052 7, fun b => (core_arithmetic_le_lem_5228 hG b).trans (hG' b)⟩
    (finrank_lt_lem_22 G _ (core_arithmetic_eq_lem_17866 hG)) (all G hG hc _ fun _ => le_rfl).1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
