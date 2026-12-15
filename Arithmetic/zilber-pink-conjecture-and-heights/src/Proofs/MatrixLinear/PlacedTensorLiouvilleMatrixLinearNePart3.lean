module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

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
  simp [Data2.IsArtinGaloisLtPred2]

theorem matrix_det_sum_ne_zero_lem_4 (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem matrix_linear_prop_lem_2256 {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2 ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2.cons h ih

private theorem matrix_linear_eq_lem_9016 {a : ConvexMeasureNs1988 M} (ha : a.IsSaturated) {q : K[X]} {m : ℕ} (hq : CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2 q m)
    (n : ℕ) : (a (n + m)).tensorLiouvilleDef_10 (matrixCoeffDef_6 q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).tensorLiouvilleDef_10 (matrixCoeffDef_6 1 n n) = a n
    rw [CoreArithmeticNs112.coeff_deg_sum_lt_lem_2, LinearMap.mulLeft_one, CoreArithmeticNs112.matrix_coeff_sum_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | @cons α β h q m hq ih =>
    have hmul : matrixCoeffDef_6 ((C α * X + C β) * q) n (n + m + 1) = matrixDef_328 α β (n + m) * matrixCoeffDef_6 q n (n + m) := by
      rw [matrix_coeff_eq_lem_4, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2, CoreArithmeticNs112.coeff_deg_sum_lt_lem_2,
        CoreArithmeticNs112.matrix_linear_eq_of_deg_lem _ _ _ fun i hi => CoreArithmeticNs112.deg_lt_of_nat_deg_lem hq.nat_deg_abs_le_lem_2 (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).tensorLiouvilleDef_10 (matrixCoeffDef_6 ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ha _ _ _ h, ih]

theorem sum_prod_mem_lem_80 (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    CoreArithmeticNs112.suppCoeffDef (1 + ∑ v, j v) (∏ v, matrixMatrixDef_274 (D.g v) 0 ^ j v) w ∈ (D.polynomialRingsDef_1168 (1 + ∑ v, j v)).1 := by
  unfold Data2.polynomialRingsDef_1168
  refine ConvexMeasureNs826.core_arithmetic_iff_lem_558.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => matrixMatrixDef_274 (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine CoreArithmeticNs112.matrix_linear_mem_of_matrix_det_lem_6 (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (CoreArithmeticNs112.deg_nat_deg_ne_zero_lem ?_)
  · exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => CoreArithmeticNs112.matrix_nat_deg_le_lem_4 _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem prod_ne_zero_lem_50 : ∃ p, D.MatrixLinearNs2764 p := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ v, matrixMatrixDef_274 (D.g v) 0 ≠ 0 := fun v h => matrix_det_sum_ne_zero_lem_4 D v <| by
    simpa [matrixMatrixDef_274, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, matrixMatrixDef_274 (D.g v) 0).roots.toFinset
  simp [matrixMatrixDef_274, eval_prod, Finset.prod_eq_zero_iff] at hs coeff_ne_zero_of_val_lem
  exact ⟨(s, 1), by simp, fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using hs coeff_ne_zero_of_val_lem v⟩

theorem matrix_linear_lt_lem_82 : D.matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ :=
  MatrixLinearNs1896.ext <| funext fun e => (D.matrix_linear_eq_lem_8132 e).trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e).symm

theorem matrix_linear_le_lem_1914 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : D.matrixLinearDef_1052 e = MatrixLinearNs1896.const ⊤ :=
  MatrixLinearNs1896.ext <| funext fun e' => (D.abs_le_lem_1034 he e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm

theorem matrix_linear_le_lem_606 {e e' : ℕ} (h : e ≤ e') : D.matrixLinearDef_1052 e ≤ D.matrixLinearDef_1052 e' :=
  MatrixLinearNs1896.convex_measure_iff_lem.2 fun n => D.mono_abs_eq_lem_10 h n

theorem matrix_linear_le_lem_910 (𝔟 : MatrixLinearNs1896 M) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b (e + 1) ⊓ D.polynomialRingsDef_1168 (e + 1)) ≤
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) + (𝔟.convex_measure_prop_lem_8 (D.matrixLinearDef_1052 (e + 1))).artinGaloisDef_56 := by
  obtain ⟨p, hp⟩ := prod_ne_zero_lem_50 D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.MatrixLinearNs2764 (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 (M := M) hq (𝔟.b (e + 1) ⊓ D.polynomialRingsDef_1168 (e + 1))
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_32, 𝔟.sat _ _ _ (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hq), D.det_eq_lem_368 hoff] at key
  have h_step_hyp_26934 : _ ≤ (𝔟.convex_measure_prop_lem_8 (D.matrixLinearDef_1052 (e + 1))).convex_measure_eq_lem_120 (-p.1, -p.2) :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_inf_left _ (D.matrix_linear_ne_zero_lem_210 le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(ConvexMeasureNs826.core_arithmetic_le_lem_1328 h_step_hyp_26934).trans_eq (MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hq)]

theorem sum_le_lem_870 (𝔟 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) ≤
    ∑ j ∈ Finset.range e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_1052 (j + 1)).convex_measure_eq_lem_120 p) := by
  induction e with
  | zero => exact (CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2 _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [matrix_linear_le_lem_910 D 𝔟 n, MatrixLinearNs1896.convex_measure_le_lem_3798 𝔟 (D.matrixLinearDef_1052 (n + 1)) hp]

theorem sum_le_lem_1140 (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.matrixLinearDef_1052 (1 + ∑ v, j v)).convex_measure_eq_lem_120 p := by
  have hF (s : Finset (Fin k)) :
      CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2 (∏ v ∈ s, matrixMatrixDef_274 (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using CoreArithmeticDirectedNs.CoreArithmeticDirectedNs2.one
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176, add_comm]
      exact (matrix_linear_prop_lem_2256 (matrix_det_sum_ne_zero_lem_4 D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.matrixLinearDef_1052 (1 + ∑ v, j v)).b 1).1 := by
    rw [← matrix_linear_eq_lem_9016 (D.matrixLinearDef_1052 _).sat (hF Finset.univ) 1, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
    convert CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (D.matrix_linear_ne_zero_lem_210 le_rfl)
      (sum_prod_mem_lem_80 D j (w := x ()) fun v => ConvexMeasureNs826.core_arithmetic_iff_lem_558.1 hx v) using 1
    · rfl
    funext r
    simp [matrix_sum_iff_lem_12, matrixCoeffDef_6, CoreArithmeticNs112.suppCoeffDef]
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (le_iSup (fun n => ((D.matrixLinearDef_1052 (1 + ∑ v, j v)).b n).map (matrixDef_770 p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [matrix_sum_iff_lem_12, matrixDef_770]

theorem sum_le_lem_1268 (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (∑ v, a v) := by
  by_cases h_eq_hyp_6070 : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_eq_hyp_6070
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast core_arithmetic_eq_lem_15176)
  push Not at h_eq_hyp_6070
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have h_step_hyp_16642 : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (h_eq_hyp_6070 v))
  have core_arithmetic_exists_lem_630 : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := h_step_hyp_16642 v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.PolynomialRingsNs1248 - ∑ v, ⌈a v⌉ := by simp [Data2.PolynomialRingsNs1248, h_step_hyp_16642, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.IsArtinGaloisLtPred2 (∑ v, a v) := by rw [Data2.IsArtinGaloisLtPred2]; omega
  rw [iInf_congr core_arithmetic_exists_lem_630, CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact (sum_le_lem_1140 D j p).trans (MatrixLinearNs1896.mono_le_lem_2 (matrix_linear_le_lem_606 D hidx) p)

end ConvexMeasureNs168
end ConvexMeasureNs2026
end PlacedTensorLiouville
