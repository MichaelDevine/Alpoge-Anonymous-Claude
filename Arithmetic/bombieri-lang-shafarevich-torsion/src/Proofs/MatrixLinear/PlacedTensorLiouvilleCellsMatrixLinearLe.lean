module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_linear_le_of_matrix_lem_82 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c ≤ h_step_hyp_22880.convexMeasureDef_436 g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (matrix_le_lem_6 _ (inf_le_inf_right _ (MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h g _))) _)

theorem matrix_linear_eq_of_det_lem_38 (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) (S : M.Sub Unit) : (MatrixLinearNs1896.const S).convexMeasureDef_436 g c = c.convexMeasureDef_810 Unit S := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (by rw [matrix_eq_of_det_lem_4 hg, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, c.convex_measure_eq_lem_7348])
  rw [matrix_linear_prop_of_matrix_lem_80, matrix_linear_prop_lem_1554]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (matrix_linear_iff_lem_1138 fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := matrix_linear_iff_lem_748.1 hw
  rw [MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 S hg, matrix_linear_iff_lem_502] at hx
  exact matrix_linear_iff_lem_932.2 ⟨x j, matrix_linear_iff_lem_482.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : ConvexMeasureNs20 M} {m : ℤ} (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m))
include hz hz'

omit hz' in
private theorem matrix_linear_eq_lem_9582 (k : ℤ) : matrix_linear_le_lem_32 c'.z k = matrix_linear_le_lem_32 c.z (k - m) := by
  rw [hz, matrix_linear_le_lem_32, FilteredRingGrading.convex_measure_eq_zero_lem_412, matrix_linear_le_lem_1516 _ (Int.cast_sub k m).symm]

omit hz in
private theorem matrix_linear_eq_lem_5124 (k : ℤ) : matrix_linear_le_lem_32 c'.z' k = matrix_linear_le_lem_32 c.z' (k + m) := by
  rw [hz', matrix_linear_le_lem_32, FilteredRingGrading.convex_measure_eq_zero_lem_412, matrix_linear_le_lem_1516 _ (m := k + m) (by simp)]

theorem matrix_linear_eq_of_det_lem_14 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) : abs_le_lem_6 𝔟 g c' = abs_le_lem_6 𝔟 g c := by
  have e : ∀ n N, coreArithmeticDef_804 (matrix_linear_le_lem_32 c'.z) n (N + m) = coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N := fun n N =>
    congrArg sum_eq_of_has_deriv_lem (funext fun i => by rw [matrix_linear_eq_lem_9582 hz]; congr 1; ring)
  have e' : ∀ n N, prod_eq_lem_8 c' n (N + m) = prod_eq_lem_8 c n N := fun n N =>
    congrArg sum_eq_of_has_deriv_lem (funext fun i => by simp only [matrix_linear_eq_lem_9582 hz, matrix_linear_eq_lem_5124 hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← matrix_linear_eq_lem_8474 𝔟 hg h.1.1 h.1.2, ← matrix_linear_eq_lem_8474 𝔟 hg h.2.1 h.2.2, lead, lead, coeffSumDef_2, coeffSumDef_2, add_right_comm, e, e, e']

theorem matrix_linear_eq_lem_7484 (S : M.Sub Unit) : (swap c').convexMeasureDef_810 Unit S = (swap c).convexMeasureDef_810 Unit S := by
  rw [matrix_linear_prop_lem_1554, matrix_linear_prop_lem_1554, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ matrix_linear_le_lem_32 (swap c).z k) ⊔ matrix_linear_le_lem_32 (swap c).z (k + 1)) ⊓ matrix_linear_le_lem_32 (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, matrix_linear_eq_lem_9582 hz, matrix_linear_eq_lem_5124 hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem det_ne_zero_lem_150 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) : 𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c := by
  rw [matrix_linear_eq_of_matrix_lem_126, matrix_linear_eq_of_matrix_lem_126, matrix_linear_eq_of_det_lem_14 hz hz' hg, matrix_linear_eq_lem_7484 hz hz']
end Cells

theorem matrix_linear_eq_of_det_lem_62 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c c' : ConvexMeasureNs20 M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c :=
  det_ne_zero_lem_150 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem convex_measure_eq_lem_6418 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c : ConvexMeasureNs20 M} (hz : c.z = 0) : 𝔟.convexMeasureDef_436 g c = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
  have hp : matrixMatrixDef_62 g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (by rw [matrix_eq_of_det_lem_4 hg, 𝔟.convex_measure_ne_zero_lem_90 hp])
  let c₀ : ConvexMeasureNs20 M := ⟨c.z, c.z', 0, c.matrix_linear_eq_lem_3368, hz ▸ ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩
  rw [← matrix_linear_eq_of_det_lem_62 hg 𝔟 (c := c) (c' := c₀) rfl rfl, matrix_linear_prop_of_matrix_lem_80, ← 𝔟.convex_measure_le_lem_962 hg]
  refine iSup_le fun j => inf_le_left.trans (matrix_linear_iff_lem_1138 fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := matrix_linear_iff_lem_748.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [matrix_linear_eq_lem_12420 c₀.int (by simp), matrix_iff_lem_126, sub_eq_zero] at h
  exact matrix_linear_iff_of_matrix_lem_50.2 ⟨x, hx, (matrix_eq_lem_434 (0 : Fin 1) x).trans h.symm⟩

section CoreArithmeticNs3920
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem matrix_linear_le_lem_1126 (h : ∀ k < i, y k ∈ U) : arithmeticAction M.W T y i - T i i • y i ∈ U := by
  rw [matrix_sum_iff_lem_12, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem matrix_coeff_eq_zero_lem (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction M.W T y i ∈ U := by
  rw [← sub_add_cancel (arithmeticAction M.W T y i) (T i i • y i)]
  exact U.add_mem (matrix_linear_le_lem_1126 hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end CoreArithmeticNs3920

private theorem coeff_le_of_matrix_lem {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    matrixDef_736 τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (matrixMatrixDef_274 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [matrixDef_736, matrixMatrixDef_274, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem matrix_linear_le_of_matrix_det_lem_30 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : MatrixLinearNs1896 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.abelianHeightsDef_4 (τ * g) z R j ≤ 𝔟.abelianHeightsDef_4 g z R j := by
  have mono := 𝔟.mono_eq_lem_88 (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (matrix_iff_lem_18.2 ?_) le_sup_right
  rw [inf_comm, MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → matrixDef_736 τ e i k = 0 := fun i k hi => by
    rw [coeff_le_of_matrix_lem h, ite_eq_right (by omega)]
  have h_step_hyp_38906 : matrixDef_736 τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [coeff_le_of_matrix_lem h, matrixMatrixDef_274, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (matrix_linear_le_lem_32 z (R - i + if i < j then 1 else 0)).linearRecurrenceDef := fun k i hk => by
    have := (matrix_linear_iff_lem_502 _ _).1 hx'.1 i
    rw [matrix_linear_eq_lem_8420 he, matrix_linear_le_lem_1516 z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have mvpoly_poly_ideal_eq_zero_lem_10 : arithmeticAction M.W (trunc K (2 * R + 1) e) (arithmeticAction M.W (matrixDef_736 τ e) y) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104], rfl⟩
  rw [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_936, matrix_eq_lem_434, matrix_linear_eq_lem_8420 he]
  rw [matrix_linear_eq_lem_8420 he] at mvpoly_poly_ideal_eq_zero_lem_10
  refine matrix_linear_iff_lem_748.2 ⟨_, Submodule.smul_mem _ (matrixDef_736 τ e (j.castLE he) (j.castLE he))⁻¹ mvpoly_poly_ideal_eq_zero_lem_10, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (matrix_coeff_eq_zero_lem hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ h_step_hyp_38906 (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (matrix_linear_le_lem_1126 hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem matrix_linear_eq_of_matrix_det_lem_68 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) : 𝔟.convexMeasureDef_436 g' c = 𝔟.convexMeasureDef_436 g c := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (by rw [matrix_eq_of_det_lem_4 hg, matrix_eq_of_det_lem_4 hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have det_eq_lem_342 : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (matrix_linear_le_of_matrix_det_lem_30 det_eq_lem_342 (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
