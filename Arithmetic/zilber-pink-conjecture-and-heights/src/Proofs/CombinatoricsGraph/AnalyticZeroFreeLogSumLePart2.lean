module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogSumLe
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem log_sum_le_lem_72 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k)
    (h₀ : E.MatrixLinearNs2764 (0, 1)) {u : A.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (matrixLinearDef_580 : A.ConvexMeasureReductionNs2 u) (hu : ConvexMeasureExactNs u R)
    (hlo : ∀ v a, (u.convex_measure_eq_lem_126 (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.convex_measure_eq_lem_126 (ρ : ℝ)).step a) :
    d.D (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      80 * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have h_step_hyp_14068 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have val_prod_le_lem_4 : (⊤ : A.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := convex_measure_eq_lem_2252 A
    rw [mass_2, val_prod_le_lem_4, CoreArithmeticExtendNs4.val_bot] at hm1
    norm_num at hm1
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_lt_hyp_894 : (0 : ℝ) < ρ := by linarith
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ h_lt_hyp_894] at this
    linarith
  have h_lt_hyp_436 : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg h_step_hyp_14068 h_lt_hyp_894.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 h_lt_hyp_894
    rwa [add_mul, div_mul_cancel₀ R h_lt_hyp_894.ne', one_mul] at h3
  have hW : CoreArithmeticNs3414 E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this h_lt_hyp_894.le)
      word := fun j => matrixLinearDef_580.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := log_sum_le_lem_96 d hk E h₀ hW hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have diff_on_diff_exists_lem_8 : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [diff_on_diff_exists_lem_8]
  have h_eq_hyp_1326 : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have := mul_le_mul_of_nonneg_right h_eq_hyp_1326 hL
  nlinarith

end AnalyticZeroFree
