module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
namespace ConvexMeasureNs168
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ} (D : Data2 M k)

theorem matrix_linear_ne_zero_lem_478 (j : ℕ) : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 - j) = j + 1 := by
  rw [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega

theorem matrix_det_sum_ne_zero_lem_4 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])

theorem sum_prod_mem_lem_80 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    CoreArithmeticNs112.suppCoeffDef (1 + ∑ v, j v) (∏ v, matrixMatrixDef_274 (D.g v) 0 ^ j v) w ∈ (D.polynomialRingsDef_1168 (1 + ∑ v, j v)).1 := by
  refine ConvexMeasureNs826.core_arithmetic_iff_lem_558.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine CoreArithmeticNs112.matrix_linear_mem_of_matrix_det_lem_6 (D.det v) (fun r => (D.z v).step (D.R v - r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (CoreArithmeticNs112.deg_nat_deg_ne_zero_lem ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase v) => CoreArithmeticNs112.matrix_nat_deg_le_lem_4 (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega

variable [Infinite K]

theorem prod_ne_zero_lem_50 : ∃ p, D.MatrixLinearNs2764 p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => CoreArithmeticDirectedNs.combinatorics_graph_ne_zero_lem_120 (matrix_det_sum_ne_zero_lem_4 D v)).exists
  exact ⟨IsConvexMeasureExistsPred2 s, convex_measure_ne_zero_lem_80 s, hs⟩

theorem matrix_linear_lt_lem_82 : D.matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ := MatrixLinearNs1896.ext (funext fun e => (D.matrix_linear_eq_lem_8132 e).trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e).symm)
theorem matrix_linear_le_lem_1914 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : D.matrixLinearDef_1052 e = MatrixLinearNs1896.const ⊤ :=
  MatrixLinearNs1896.ext (funext fun e' => (D.abs_le_lem_1034 he e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm)
theorem matrix_linear_le_lem_606 {e e' : ℕ} (h : e ≤ e') : D.matrixLinearDef_1052 e ≤ D.matrixLinearDef_1052 e' := D.mono_abs_eq_lem_10 h

theorem matrix_linear_le_lem_910 (𝔟 : MatrixLinearNs1896 M) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b (e + 1) ⊓ D.polynomialRingsDef_1168 (e + 1)) ≤
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) + (𝔟.convex_measure_prop_lem_8 (D.matrixLinearDef_1052 (e + 1))).artinGaloisDef_56 := by
  obtain ⟨s, hs⟩ := prod_ne_zero_lem_50 D
  have hs' : D.MatrixLinearNs2764 (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h ⊢
    linear_combination -h)⟩
  rw [CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hs.1, CoreArithmeticNs170.Sub.matrix_eq_lem_32, 𝔟.sat _ _ e (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hs.1), D.det_eq_lem_368 hs', add_comm,
    ← MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hs.1]
  refine add_le_add le_rfl (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e + 1) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_)))
  exact inf_le_inf_left _ (D.matrix_linear_ne_zero_lem_210 le_rfl)

theorem sum_le_lem_870 (𝔟 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) ≤
    ∑ j ∈ Finset.range e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_1052 (j + 1)).convex_measure_eq_lem_120 p) := by
  induction e with
  | zero => simp [CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (matrix_linear_le_lem_910 D 𝔟 e).trans (add_le_add ih (MatrixLinearNs1896.convex_measure_le_lem_3798 _ _ hp))

theorem sum_le_lem_1140 (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.matrixLinearDef_1052 (1 + ∑ v, j v)).convex_measure_eq_lem_120 p := by
  intro x hx
  have sat := MatrixLinearNs254.CoreArithmeticNs426.sum_prod_mem_of_mvpoly_poly_lem (a := D.matrix_linear_le_lem_2438 (1 + ∑ v, j v)) Finset.univ fun v =>
    (MatrixLinearNs254.CoreArithmeticNs426.matrix_linear_prop_of_mvpoly_poly_lem_16 (D.abs_eq_lem_414 _) (matrix_det_sum_ne_zero_lem_4 D v)).pow (j v)
  have mem : (fun _ => x ()) ∈ (D.matrix_linear_le_lem_2438 (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
    convert D.matrix_linear_ne_zero_lem_210 le_rfl (sum_prod_mem_lem_80 D j (w := x ()) (ConvexMeasureNs826.core_arithmetic_iff_lem_558.1 hx)) using 1
    funext r
    simp [matrix_sum_iff_lem_12, matrixCoeffDef_6, CoreArithmeticNs112.suppCoeffDef, matrixMatrixDef_274]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.matrixLinearDef_1052 (1 + ∑ v, j v)).b e).map (matrixDef_770 p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [matrix_sum_iff_lem_12, matrixDef_770]

theorem sum_le_lem_1268 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (∑ v, a v) := by
  by_cases h : ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have core_arithmetic_eq_of_matrix_lem_476 : ∀ v, (D.R v - j v : ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le : ∑ v, a v ≤ D.PolynomialRingsNs1248 - (∑ v, j v : ℕ) := by
      rw [Data2.PolynomialRingsNs1248, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => core_arithmetic_eq_of_matrix_lem_476 v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti le)
    change _ ≤ (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 _)).convex_measure_eq_lem_120 p
    rw [matrix_linear_ne_zero_lem_478, add_comm]
    exact (iInf_mono fun v => by rw [core_arithmetic_eq_of_matrix_lem_476, ← (D.int v).1]).trans (sum_le_lem_1140 D j p)
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 h
    have le : (D.R v + 1 : ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 core_arithmetic_eq_lem_15176)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le

end ConvexMeasureNs168
end ConvexMeasureNs2026
end PlacedTensorLiouville
