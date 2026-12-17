import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.ExpFinsetNs2
open Fintype (card)

theorem card_le_of_finset_lem_15 {σ : Type} [Fintype σ] (S : Finset (σ → ℤ)) (B : ℕ)
    (h : ∀ i, (S.image fun p => p i).card ≤ B) : S.card ≤ B ^ card σ := by
  classical
  have hsub : S ⊆ Fintype.piFinset fun i => S.image fun p => p i := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hp
  calc S.card ≤ (Fintype.piFinset fun i => S.image fun p => p i).card := Finset.card_le_card hsub
    _ = ∏ i, (S.image fun p => p i).card := Fintype.card_piFinset _
    _ ≤ B ^ (Finset.univ : Finset σ).card := Finset.prod_le_pow_card _ _ _ fun i _ => h i
    _ = B ^ card σ := by rw [Finset.card_univ]

theorem exp_le_lem_70 {m : ℕ} {P c J : ℝ} (hm : m ≠ 0) (hP : 0 ≤ P) (hc : 0 < c)
    (aux_sym_5952 : ((2 * m).factorial : ℝ) * P * c ^ 2 ≤ J) : (P * J) ^ m ≤ Real.exp (J / c) := by
  have hF : (1 : ℝ) ≤ (2 * m).factorial :=
      by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  have hx : 0 ≤ J / c := div_nonneg h_step_35628 hc.le
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (x := J / c) hx (2 * m))
  rw [le_div_iff₀ (by positivity)]
  have hPJ : 0 ≤ P * J := mul_nonneg hP h_step_35628
  have key : ((2 * m).factorial : ℝ) * (P * J) ≤ (J / c) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_5952 h_step_35628]
  calc (P * J) ^ m * ((2 * m).factorial : ℝ) ≤ (P * J) ^ m * ((2 * m).factorial : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hF hm) (pow_nonneg hPJ _)
    _ = (((2 * m).factorial : ℝ) * (P * J)) ^ m := by ring
    _ ≤ ((J / c) ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg (by positivity) hPJ) key m
    _ = (J / c) ^ (2 * m) := by rw [← pow_mul]

end aux_sym_4781.aux_sym_2335.ExpFinsetNs2

end

end
