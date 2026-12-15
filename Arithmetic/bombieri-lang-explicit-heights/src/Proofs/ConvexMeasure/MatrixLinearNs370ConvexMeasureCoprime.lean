module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2256
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart16
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22
import Proofs.CoreArithmetic.CoreArithmeticEntriesNsMatrixLinearMem

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs906.convex_measure_prop_of_coprime_lem (S : ConvexMeasureNs906 M) {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) {k : ℕ} (D D' : Data2 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = matrixDef_26 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.CoreArithmeticNs50 ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_step_hyp_7160 : ∀ f' g', IsCoprime f' g' → sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) = ((sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.mvpoly_poly_weighted_homog_le_lem_2 (coeffDef_78 f g s) ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    CoreArithmeticEntriesNs.inj_eq_lem_276 hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum_exists_lem_22 n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @CoreArithmeticEntriesNs.core_arithmetic_eq_of_coprime_sum_lem _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have abelian_heights_eq_lem_3072 := convex_measure_ne_of_coprime_sum_lem hb hG h h' hd hfg
  by_cases coreArithmeticDef_1500 : f * y = g * x
  · rw [abelian_heights_eq_lem_3072.1 coreArithmeticDef_1500, split hfg coreArithmeticDef_1500 s]
    congr 3
  ·
    obtain ⟨f', g', hc, h_step_hyp_13770⟩ := CoreArithmeticEntriesNs.coprime_eq_lem (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, CoreArithmeticEntriesNs.core_arithmetic_dvd_lem_4, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (CoreArithmeticEntriesNs.nat_deg_sum_ne_zero_lem_4 b n) (CoreArithmeticEntriesNs.nat_deg_sum_ne_zero_lem_4 b n) hd.symm
    have matrix_linear_mem_of_val_lem_10 := h_step_hyp_7160 f' g' hc
    rw [(convex_measure_ne_of_coprime_sum_lem hb hG h h' hd hc).1 h_step_hyp_13770] at matrix_linear_mem_of_val_lem_10
    have low := abelian_heights_eq_lem_3072.2 coreArithmeticDef_1500
    obtain rfl : G = 0 := by omega
    rw [split hc h_step_hyp_13770 s, Int.toNat_eq_zero.2 (by omega)]
    simp
end PlacedTensorLiouville.MatrixLinearNs370
