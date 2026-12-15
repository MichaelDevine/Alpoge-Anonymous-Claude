module
public import Proofs.ArtinGalois.CurvesSumStruct178
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Polynomial AbcStatement

private theorem log_sum_le_lem_26 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (g a) (∑ i ∈ s, g i)]

theorem core_arithmetic_le_lem_2548 : CoeffNatDegStruct8 := by
  intro F _ _ p p' e e' H H' hH h_lt_hyp_1960 hp hp' hpc h_step_hyp_42268 n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (log_sum_le_lem_26 _ _).trans ?_
    have diff_on_diff_exists_lem_8 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_abs_hyp_36 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [log_height_le_lem_132 (p.coeff x.1) (p'.coeff x.2), hpc x.1, h_step_hyp_42268 x.2]
    have h_card_hyp_132 : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum h_abs_hyp_36
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right h_card_hyp_132 (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have IsPolyCoeffNatDegLePred6 : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt IsPolyCoeffNatDegLePred6, mvpoly_poly_sum_ne_zero_lem_2]
    exact hpos

end Corollaries.Curves
