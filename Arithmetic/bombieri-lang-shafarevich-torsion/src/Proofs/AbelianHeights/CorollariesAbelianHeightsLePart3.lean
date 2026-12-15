module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

private lemma abelian_heights_le_lem_646 (x k : ℤ) : 1 ≤ prodDef_90 x k := by
  unfold prodDef_90
  apply Nat.succ_le_of_lt
  refine Finset.prod_pos fun p hp => ?_
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma abelian_heights_le_lem_1116 (W : WeierstrassCurve ℤ) {a b : ℝ} (hab : a ≤ b) :
    (abelianHeightsDef_422 W : ℝ) ^ a ≤ (abelianHeightsDef_422 W : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast abelian_heights_le_lem_646 W.c₄ W.Δ) hab

private lemma abelian_heights_le_lem_810 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) :
    0 ≤ logTameCond W :=
  div_nonneg (finsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)

private lemma abelian_heights_le_lem_258 {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 1 / ((m : ℝ) + 1) ≤ δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, hm.le⟩

theorem abelian_heights_eq_lem_1648 : IsCoreArithmeticEqPred2364 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := abelian_heights_le_lem_258 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_1116 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := abelian_heights_le_lem_258 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_1116 W (by linarith))
      (Nat.cast_nonneg _)
  · intro C h δ hδ
    obtain ⟨m, hm⟩ := abelian_heights_le_lem_258 hδ
    refine ⟨C m, fun W hΔ hW => (h m W hΔ hW).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := abelian_heights_le_lem_258 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abelian_heights_le_lem_810 W)) le_rfl
  · intro A h δ hδ d
    obtain ⟨m, hm⟩ := abelian_heights_le_lem_258 hδ
    refine ⟨A d m, fun F _ _ hd W hΔ => (h d m F hd W hΔ).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abelian_heights_le_lem_810 W)) le_rfl

end Corollaries
