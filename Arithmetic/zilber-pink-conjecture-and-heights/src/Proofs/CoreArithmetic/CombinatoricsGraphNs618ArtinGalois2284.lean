module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod108
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs476
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem artin_galois_prop_lem_2284 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364] (sumDef_204 : σ → ℕ)
    [∀ α, NeZero (sumDef_204 α)] (log_height_le_lem_26 : ∀ α, sumDef_204 α ∣ matrix_linear_exists_lem_1364) (Ω : σ → ℕ)
    (h_step_hyp_48240 : ∀ α, (towerBound → ZMod (sumDef_204 α)) → w.A.M.F) (h_step_hyp_43196 S : σ → (towerBound → ZMod matrix_linear_exists_lem_1364) → w.A.M.F)
    (h_mem_hyp_1628 : ∀ α X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (h_step_hyp_48240 α X) ∧ (h_step_hyp_48240 α X).integrable_integral_eq_of_tendsto_lem = 0)
    (h_step_hyp_56102 : ∀ α X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (h_step_hyp_43196 α X) ∧ (h_step_hyp_43196 α X).integrable_integral_eq_of_tendsto_lem = 0)
    (hS : ∀ α X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (S α X) ∧ (S α X).integrable_integral_eq_of_tendsto_lem = 0) (r : ℝ≥0) {ρ : ℝ}
    (h_step_hyp_49442 : ∀ α (X : towerBound → ZMod matrix_linear_exists_lem_1364), MatrixLinearNs1134 X →
      dist ((h_step_hyp_48240 α (zmodZmodDef_108 (sumDef_204 α) X) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / Ω α)) ⊞₂
          (h_step_hyp_43196 α X ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → towerBound → ZMod matrix_linear_exists_lem_1364) (hL : MatrixLinearNs1134 fun ω k => L k ω) :
    dist ((core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k))) ⊞₂
          r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => h_step_hyp_43196 k.1 (L k)) ⊞₂
          r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨h_step_hyp_10218, h_eq_hyp_4546⟩ := convex_measure_iff_lem_316.1 hL
  haveI core_arithmetic_eq_lem_15176 : ∀ k : σ × Fin N, NeZero (matrix_linear_exists_lem_1364 / sumDef_204 k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne matrix_linear_exists_lem_1364)) (log_height_le_lem_26 k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (sumDef_204 k.1)))).ne'⟩
  have h_step_hyp_10702 := (convex_measure_iff_lem_316.1 (core_arithmetic_eq_of_zmod_lem_218 (fun k : σ × Fin N => sumDef_204 k.1) (fun k => matrix_linear_exists_lem_1364 / sumDef_204 k.1)
    (fun k => Nat.mul_div_cancel' (log_height_le_lem_26 k.1)) L hL)).1
  have h_step_hyp_49282 : ∀ k : σ × Fin N, MatrixLinearNs1134 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) := fun k =>
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (h_step_hyp_10702 k)
  have h_step_hyp_29060 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (h_eq_hyp_4546.1 k).comp (fun x : ZMod matrix_linear_exists_lem_1364 => x.val / Ω k.1)
  have h_step_hyp_13050 : ∀ k : σ × Fin N, IsConvexMeasureEqPred184 (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have h_lin_indep_hyp_92 : CombinatoricsGraphNs454 fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 h_eq_hyp_4546 h_step_hyp_13050
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) :=
    (artin_galois_eq_lem_10080 w.A h_lin_indep_hyp_92 h_step_hyp_29060).symm
  have hcf : ∀ k : σ × Fin N, IsConvexMeasureEqPred184 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [zmodZmodDef_108, h]
  have ha : ∀ k : σ × Fin N, ConvexMeasureConeNs2 (L k) (h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k))) ∧
      (h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k))).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨((h_mem_hyp_1628 k.1 _ (h_step_hyp_49282 k)).1).mono (hcf k), (h_mem_hyp_1628 k.1 _ (h_step_hyp_49282 k)).2⟩
  have hb : ∀ k : σ × Fin N, ConvexMeasureConeNs2 (L k) (h_step_hyp_43196 k.1 (L k)) ∧ (h_step_hyp_43196 k.1 (L k)).integrable_integral_eq_of_tendsto_lem = 0 := fun k => h_step_hyp_56102 k.1 _ (h_step_hyp_10218 k)
  have hs : ∀ k : σ × Fin N, ConvexMeasureConeNs2 (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).integrable_integral_eq_of_tendsto_lem = 0 := fun k => hS k.1 _ (h_step_hyp_10218 k)
  have hf : ∀ k : σ × Fin N, ConvexMeasureConeNs2 (L k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ∧
      (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨(convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) (h_step_hyp_29060 k)).mono (h_step_hyp_13050 k), combinatorics_graph_eq_zero_lem_344 _ (h_step_hyp_29060 k)⟩
  rw [h_step_hyp_47076, core_arithmetic_eq_lem_22364 w.A h_eq_hyp_4546 _ _ _ ha hb hf r, core_arithmetic_eq_lem_5942 w.A h_eq_hyp_4546 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, ConvexMeasureConeNs22 (absDef_476 w.A (L k)) := fun k => core_arithmetic_mem_lem_642 w.A (L k)
  have hx : ∀ k : σ × Fin N, ((h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) ⊞₂
      r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_step_hyp_43196 k.1 (L k) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1))) ∈ absDef_476 w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ∈
      absDef_476 w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := sum_eq_lem_2044 w.A h_eq_hyp_4546 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) ⊞₂
      r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (h_step_hyp_43196 k.1 (L k) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    h_step_hyp_49442 k.1 (L k) (h_step_hyp_10218 k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | coeff_ne_zero_of_val_lem
  · have : dist (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => ((h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) ⊞₂
        r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_step_hyp_43196 k.1 (L k) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1))))
        (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := coeff_ne_zero_of_val_lem
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((h_step_hyp_48240 k.1 (zmodZmodDef_108 (sumDef_204 k.1) (L k)) ⊞₂
        r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (h_step_hyp_43196 k.1 (L k) ⊞₂ r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end AnalyticZeroFree
