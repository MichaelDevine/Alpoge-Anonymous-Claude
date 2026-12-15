module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open AnalyticZeroFree

namespace CoreArithmeticNs3884

theorem exp_le_lem_456 {η : ℝ} (hη : η < 1) : (1 - η) * (Real.exp η - 1) ≤ η := by
  have hpos := Real.exp_pos η
  have h := Real.add_one_le_exp (-η)
  rw [Real.exp_neg] at h
  have h1 : (-η + 1) * Real.exp η ≤ (Real.exp η)⁻¹ * Real.exp η :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [inv_mul_cancel₀ hpos.ne', neg_add_eq_sub] at h1
  have h2 : (1 - η) * (Real.exp η - 1) = (1 - η) * Real.exp η - (1 - η) := by ring
  linarith

theorem telescope (g : CoreArithmeticNs2422) {m n : ℕ} (hmn : m ≤ n) :
    (1 - g.η) * (g.β * Real.exp (n * g.η) - g.β * Real.exp (m * g.η)) ≤
      ∑ i ∈ Finset.Ico m n, g.η * (g.β * Real.exp (i * g.η)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have hE : Real.exp (((n + 1 : ℕ) : ℝ) * g.η) = Real.exp (n * g.η) * Real.exp g.η := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have core_arithmetic_exists_lem_630 := exp_le_lem_456 (η := g.η) (by linarith [g.prop_fld_1322])
    have hB : 0 < g.β * Real.exp (n * g.η) := mul_pos g.val_fld_5168 (Real.exp_pos _)
    have h3 : (1 - g.η) * (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η) - g.β * Real.exp (n * g.η)) =
        (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) := by rw [hE]; ring
    have h4 : (g.β * Real.exp (n * g.η)) * ((1 - g.η) * (Real.exp g.η - 1)) ≤
        (g.β * Real.exp (n * g.η)) * g.η := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_630 hB.le
    nlinarith

theorem sum_le_lem_1100 (g : CoreArithmeticNs2422) {iA artinGaloisDef_970 : ℕ} (htA : artinGaloisDef_970 ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (artinGaloisDef_970 * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (artinGaloisDef_970 * g.η) ≤ a₂) :
    (g.convexMeasureDef_346 iA artinGaloisDef_970).wittSubspaceDef_534 (g.β * Real.exp (artinGaloisDef_970 * g.η)) a₂ Q =
      ∑ i ∈ Finset.Ico iA artinGaloisDef_970, g.η * (g.β * Real.exp (i * g.η)) := by
  have h_sum_mem_hyp_10 : Finset.Ico iA artinGaloisDef_970 = (Finset.range g.K).filter (fun i => iA ≤ i ∧ i < artinGaloisDef_970) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [h_sum_mem_hyp_10, WittSubspaceNs8.wittSubspaceDef_534, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have htop : 0 < g.β * Real.exp (artinGaloisDef_970 * g.η) := mul_pos g.val_fld_5168 (Real.exp_pos _)
  have ha0 : 0 ≤ a₂ := le_trans htop.le ha
  by_cases hA : iA ≤ i ∧ i < artinGaloisDef_970
  · have hmono : g.β * Real.exp (iA * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.1) g.val_fld_6058.le)) g.val_fld_5168.le
    have h_exp_hyp_16 : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (artinGaloisDef_970 * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA.2.le) g.val_fld_6058.le)) g.val_fld_5168.le
    have h_eq_hyp_1016 : 3 * (g.β * Real.exp (artinGaloisDef_970 * g.η)) / (Q : ℝ) ≤ g.β * Real.exp (i * g.η) := by
      rcases Nat.eq_zero_or_pos Q with hQ | hQ
      · subst hQ; simp only [Nat.cast_zero, div_zero]; exact (mul_pos g.val_fld_5168 (Real.exp_pos _)).le
      · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
        rw [div_le_iff₀ hQ']
        nlinarith
    rw [if_pos h_eq_hyp_1016, if_pos hA]
    simp only [CoreArithmeticNs2422.convexMeasureDef_346, if_pos hA, Nat.cast_one, one_mul, NNReal.coe_one, mul_one]
    rw [min_eq_left (le_trans h_exp_hyp_16 ha)]
  · rw [if_neg hA]
    split_ifs
    · simp only [CoreArithmeticNs2422.convexMeasureDef_346, if_neg hA, Nat.cast_zero, zero_mul, min_eq_left ha0, mul_zero]
    · rfl

end CoreArithmeticNs3884

theorem exp_le_lem_148 (g : CoreArithmeticNs2422) {iA artinGaloisDef_970 : ℕ} (htA : artinGaloisDef_970 ≤ g.K) {a₂ : ℝ} {Q : ℕ}
    (h3 : 3 * (g.β * Real.exp (artinGaloisDef_970 * g.η)) ≤ Q * (g.β * Real.exp (iA * g.η)))
    (ha : g.β * Real.exp (artinGaloisDef_970 * g.η) ≤ a₂) :
    (1 - g.η) * (g.β * Real.exp (artinGaloisDef_970 * g.η) - g.β * Real.exp (iA * g.η)) ≤
        (g.convexMeasureDef_346 iA artinGaloisDef_970).wittSubspaceDef_534 (g.β * Real.exp (artinGaloisDef_970 * g.η)) a₂ Q ∧
      0 ≤ (g.convexMeasureDef_346 iA artinGaloisDef_970).wittSubspaceDef_534 (g.β * Real.exp (artinGaloisDef_970 * g.η)) a₂ Q := by
  rw [CoreArithmeticNs3884.sum_le_lem_1100 g htA h3 ha]
  refine ⟨?_, Finset.sum_nonneg fun i _ => ?_⟩
  · rcases le_total iA artinGaloisDef_970 with h | h
    · exact CoreArithmeticNs3884.telescope g h
    · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
      have hle : g.β * Real.exp (artinGaloisDef_970 * g.η) ≤ g.β * Real.exp (iA * g.η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) g.val_fld_6058.le)) g.val_fld_5168.le
      have h1 : 0 ≤ 1 - g.η := by linarith [g.prop_fld_1322]
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  · exact mul_nonneg g.val_fld_6058.le (mul_nonneg g.val_fld_5168.le (Real.exp_pos _).le)

end AnalyticZeroFree.Field.Quantitative
