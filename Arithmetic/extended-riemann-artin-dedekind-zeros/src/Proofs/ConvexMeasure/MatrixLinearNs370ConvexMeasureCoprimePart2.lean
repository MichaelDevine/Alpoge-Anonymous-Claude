module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNs2256Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2
import Proofs.MatrixLinear.CoreArithmeticEntriesNsMatrixLinearMemPart3

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs906.convex_measure_prop_of_coprime_lem (S : ConvexMeasureNs906 M) {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) {k : ℕ} (D D' : Data2 M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = matrixDef_26 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.CoreArithmeticNs50 ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_step_hyp_7160 : ∀ f' g', IsCoprime f' g' →
      sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) =
      ((sumDef_72 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.mvpoly_poly_weighted_homog_le_lem_2 (coeffDef_78 f g s) ⊞₂ D.matrixLinearDef_38.convex_measure_eq_lem_120 (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (CoreArithmeticEntriesNs.inj_eq_lem_276 hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum_exists_lem_22 n Finset.univ _ l hb
  have key {f g} := convex_measure_ne_of_coprime_sum_lem (f := f) (g := g) hb hG h h' hd
  have fib {f g} := CoreArithmeticEntriesNs.core_arithmetic_eq_of_coprime_sum_lem (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases coreArithmeticDef_1500 : f * y = g * x
  · rw [(key hfg).1 coreArithmeticDef_1500, fib hfg coreArithmeticDef_1500 s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := h_step_hyp_7160 f₀ g₀ h₀; have h2 := (key hfg).2 coreArithmeticDef_1500
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [CoreArithmeticNs3666.zero_smul']

end PlacedTensorLiouville.MatrixLinearNs370
