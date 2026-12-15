module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.MatrixLinearNs1650PolynomialRingsMemPart2
import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearEqPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

private theorem convex_measure_eq_lem_5062 {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (i : Fin (r + 1))
    (m : ℕ) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U i m - convexMeasureDef_830 c U i (m + 1)) = (c i m - c i (m + 1)) • PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U := by
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, convexMeasureDef_830]
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem convex_measure_eq_of_zmod_lem_262 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) {E : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (convexMeasureDef_830 c U) E = S.polynomial_rings_mem_lem_2 (PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U) n (fun α ω => E ω α) (ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_4 n c) := by
  have hpf : CombinatoricsGraphNs812 p (PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_10 hU.measurableSet hUI
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.primeZmodDef_20, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120.polynomial_rings_mem_lem_2]
  refine PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5068 fun α _ => ?_
  have h_eq_hyp_4118 : MatrixLinearNs1134 fun ω => E ω α := ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE).1 α
  calc core_arithmetic_prop_lem_1546 (Finset.range n) (fun m => S.G (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_830 c U α m - convexMeasureDef_830 c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = core_arithmetic_prop_lem_1546 (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U) n (m + 1)
          fun ω => E ω α) :=
        PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5068 fun m hm => by
          rw [convex_measure_eq_lem_5062 hUI α m, S.matrix_linear_eq_lem_7334 hpf _ (Finset.mem_range.1 hm) h_eq_hyp_4118]
    _ = core_arithmetic_prop_lem_1546 Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U) n (j + 1)
          fun ω => E ω α) :=
        PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 (S.abs_prop_lem_10 h_eq_hyp_4118).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem sum_mem_lem_172 (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m artin_galois_eq_lem_8704 ih =>
    rw [Finset.sum_Ico_succ_top artin_galois_eq_lem_8704, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem sum_le_lem_560 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_4 n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_4 n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := sum_mem_lem_172 (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end ArtinDedekindLSeries.ConvexMeasureNs188
