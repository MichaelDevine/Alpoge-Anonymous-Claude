module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs796SubmoduleAbsMemPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs344CombinatoricsGraphEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem convex_measure_eq_lem_868 {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.WittSubspaceNs26 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨ArtinGaloisNs842, h_mem_hyp_258⟩ : ∃ ArtinGaloisNs842 : ℝ, ArtinGaloisNs842 = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have h_le_hyp_13376 : 0 < ArtinGaloisNs842 := by rw [h_mem_hyp_258]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = ArtinGaloisNs842 := ⟨⟨ArtinGaloisNs842, h_le_hyp_13376.le⟩, rfl⟩
  have val_fld_5594 : 0 < C := NNReal.coe_pos.mp (hC ▸ h_le_hyp_13376)
  refine ⟨C, val_fld_5594, fun j i => ?_⟩
  have core_arithmetic_exists_lem_630 : ∀ a, (C⁻¹ • y).step a = y.step (ArtinGaloisNs842 * a) := by
    intro a
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero val_fld_5594.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have h_step_hyp_54458 : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold HasHasseSchmidtDerivationKernel
  intro a
  rw [core_arithmetic_exists_lem_630, core_arithmetic_exists_lem_630]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) 0 (convexMeasureDef_80 p j a)) = 1 := by
      rw [show (fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) 0 (convexMeasureDef_80 p j a)) =
          fun a => (((1 : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p)) ^ convexMeasureDef_80 p j a from funext fun a => by simp [convexMeasureDef_578]]
      exact N.convex_measure_eq_lem_3476 p j
    rw [hφ, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have h_le_hyp_2832 : j = D + k := by omega
    have hper : ConvexMeasureNs2114 p D fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a) := by
      intro b
      have hfl : convexMeasureDef_80 p j (b + 1 / (p : ℝ) ^ D) = convexMeasureDef_80 p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold convexMeasureDef_80
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [h_le_hyp_2832, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold convexMeasureDef_578
      have h := MatrixLinearNs344.combinatorics_graph_eq_lem_4744 (AlgClosureLoc6 p) p (-1 * (convexMeasureDef_80 p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (convexMeasureDef_80 p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * convexMeasureDef_80 p j b + -1 by ring] at h
      exact h.symm
    have h_step_hyp_62476 : ConvexMeasureCellNs fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a) :=
      (ConvexMeasureNs796.convex_measure_ne_zero_lem_20 p j).map _
    have h_coeff_eq_hyp_48 := hfp D (by omega) _ h_step_hyp_62476 hper (ArtinGaloisNs842 * a)
    refine h_coeff_eq_hyp_48.trans (y.anti ?_)
    have h_step_hyp_56208 : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [h_le_hyp_2832, pow_add]
    have h_lt_hyp_1840 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [h_step_hyp_56208]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ ArtinGaloisNs842 * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have norm_le_lem_26 : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ ArtinGaloisNs842 := by rw [h_mem_hyp_258]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ ArtinGaloisNs842 * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 h_step_hyp_54458.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have h_eq_hyp_6070 : 2 * A < ArtinGaloisNs842 * (i / (p : ℝ) ^ j) := by
      have h_step_hyp_56208 : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ h_step_hyp_56208 h_step_hyp_54458]
        linarith
      have h_step_hyp_5396 : ArtinGaloisNs842 / (p : ℝ) ^ D₀ ≤ ArtinGaloisNs842 * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq h_le_hyp_13376.le
      have hCA : 2 * A < ArtinGaloisNs842 / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ h_step_hyp_56208, h_mem_hyp_258, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA h_step_hyp_56208.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) h_step_hyp_56208.le) (by linarith)
        have matrix_linear_eq_lem_9940 : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : ArtinGaloisNs842 * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ polynomial_rings_le_of_mvpoly_poly_lem_152]
      exact le_top
    · have mvpoly_poly_ideal_exists_lem_42 : A < ArtinGaloisNs842 * a := by nlinarith
      rw [hbot _ mvpoly_poly_ideal_exists_lem_42, CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906]
      exact bot_le

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2188
