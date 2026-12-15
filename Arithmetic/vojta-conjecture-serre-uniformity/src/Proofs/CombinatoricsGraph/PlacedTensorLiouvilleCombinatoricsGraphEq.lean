module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIff
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMvpolyPolySupp

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace MatrixLinearNs254
open CoreArithmeticNs170.Sub ConvexMeasureNs826
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (𝔟 : MatrixLinearNs1896 M) (Λ : ConvexMeasureNs412 K)

theorem combinatorics_graph_eq_of_sum_lem_20 (e : ℕ) : matrixLinearDef_900 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, matrixLinearDef_900 (𝔟.b (mvpolyPolySuppDef Λ.q r e)) := matrix_le_of_sum_lem Λ.q_pos 𝔟.b e

theorem combinatorics_graph_eq_lem_5400 (e : ℕ) :
    matrixLinearDef_900 ((𝔟.pull Λ).b (e + 1)) - matrixLinearDef_900 ((𝔟.pull Λ).b e) = matrixLinearDef_900 (𝔟.b (e / Λ.q + 1)) - matrixLinearDef_900 (𝔟.b (e / Λ.q)) := by
  rw [combinatorics_graph_eq_of_sum_lem_20, combinatorics_graph_eq_of_sum_lem_20, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (core_arithmetic_ne_lem_214 Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(core_arithmetic_ne_lem_214 Λ.q_pos r e).2 hr, sub_self]

theorem surj_eq_lem_32 : (𝔟.pull Λ).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 := by
  simp only [MatrixLinearNs1896.artinGaloisDef_56, combinatorics_graph_eq_lem_5400]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => matrixLinearDef_900 (𝔟.b (m + 1)) - matrixLinearDef_900 (𝔟.b m)

theorem combinatorics_graph_eq_lem_4774 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).artinGaloisDef_56 - matrixLinearDef_900 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.artinGaloisDef_56 - matrixLinearDef_900 (𝔟.b m)) := by
  rw [surj_eq_lem_32, combinatorics_graph_eq_of_sum_lem_20, Finset.sum_congr rfl fun r _ => by rw [core_arithmetic_eq_lem_15738 r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem combinatorics_graph_iff_lem_120 : (𝔟.pull Λ).ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← combinatorics_graph_eq_lem_4774]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).convex_measure_eq_of_mono_lem_38 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (combinatorics_graph_eq_lem_4774 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem combinatorics_graph_eq_lem_660 : (𝔟.pull Λ).matrix_linear_le_lem_12 = Λ.q * 𝔟.matrix_linear_le_lem_12 := by
  by_cases h : 𝔟.ConvexMeasureNs128
  · have h' := ((combinatorics_graph_iff_lem_120 𝔟 Λ).2 h).tendsto_prop_of_matrix_lem.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (combinatorics_graph_eq_lem_4774 𝔟 Λ)) (h.tendsto_prop_of_matrix_lem.const_mul _)
  · rw [MatrixLinearNs1896.matrix_linear_le_lem_12, MatrixLinearNs1896.matrix_linear_le_lem_12, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (combinatorics_graph_iff_lem_120 𝔟 Λ).1 h), mul_zero]

theorem combinatorics_graph_eq_lem_5170 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (matrixDef_770 p e).submatrix id (IsArtinGaloisLtPred2 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (mvpolyPolySuppDef Λ.q r e - 1))) • matrixDef_770 (Λ.φ p.1, Λ.φ p.2) (mvpolyPolySuppDef Λ.q r e) := by
  ext _ j
  have h := (core_arithmetic_iff_lem_1008 r.2).1 (show mvpolyPolySuppDef Λ.q r e - 1 < mvpolyPolySuppDef Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, mvpolyPolySuppDef Λ.q r e - 1 = j + d := ⟨mvpolyPolySuppDef Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, matrixDef_770, IsArtinGaloisLtPred2, Matrix.smul_apply, Λ.det_deriv_iff_lem, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem matrix_eq_lem_2380 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).convex_measure_eq_lem_120 p = 𝔟.convex_measure_eq_lem_120 (Λ.φ p.1, Λ.φ p.2) := by
  refine matrix_linear_eq_lem_3872 (iSup_le fun e => ?_) ?_
  · refine (congrArg (CoreArithmeticNs170.Sub.map _) (sum_lt_lem_6 𝔟.b e)).trans_le
      (matrix_linear_le_of_matrix_lem_68 (core_arithmetic_eq_of_bij_lem_2 Λ.q_pos e) fun r => ?_)
    rw [combinatorics_graph_eq_lem_5170]
    exact (core_arithmetic_le_lem_4274 _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (matrixDef_770 (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (core_arithmetic_ne_zero_lem_720 Λ hp), surj_eq_lem_32]

theorem matrix_coeff_eq_lem_20 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrixMatrixDef_274 g i ^ Λ.q = expand K Λ.q (matrixMatrixDef_274 (g.map Λ.φ) i) :=
  core_arithmetic_eq_lem_20020 Λ (g i 0) (g i 1)

theorem matrix_coeff_eq_lem_22 (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * matrixDef_736 g (Λ.q * m)).submatrix (IsArtinGaloisLtPred2 n r') (IsArtinGaloisLtPred2 _ r) =
      (matrixMatrixDef_274 g 0 ^ (r : ℕ) * matrixMatrixDef_274 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (mvpolyPolySuppDef Λ.q r' n) (mvpolyPolySuppDef Λ.q r (Λ.q * m)) * matrixDef_736 (g.map Λ.φ) (mvpolyPolySuppDef Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [matrix_linear_eq_lem_4592, matrix_linear_eq_lem_4592]
  refine coeff_eq_of_nat_deg_lem_44 (f := fun j => matrixMatrixDef_274 g 0 ^ (IsArtinGaloisLtPred2 _ r j : ℕ) * matrixMatrixDef_274 g 1 ^ (Λ.q * m - 1 - IsArtinGaloisLtPred2 _ r j))
    (nat_deg_lt_of_matrix_lem g r) (fun j => ?_) n r'
  have hm := core_arithmetic_eq_lem_15738 r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : mvpolyPolySuppDef Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [IsArtinGaloisLtPred2, h₁, h₂, map_mul, _root_.map_pow, ← matrix_coeff_eq_lem_20, ← pow_mul, pow_add]
  ring

theorem combinatorics_graph_eq_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).mvpoly_poly_ideal_eq_zero_lem_10 g n = ConvexMeasureNs1988.pull Λ.q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine matrix_linear_eq_lem_3872 (iSup_le fun e => ?_) ?_
  · refine (mono_eq_lem_32 (artin_galois_eq_lem_7100 _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (CoreArithmeticNs170.Sub.map _) (matrix_linear_eq_lem_1532 hg _)).trans (CoreArithmeticNs170.Sub.matrix_eq_lem_46 _ _ _)).trans_le ?_
    refine matrix_linear_le_lem_720 Λ.q_pos fun r' r => ?_
    rw [matrix_coeff_eq_lem_22, ← Matrix.inv_eq_left_inv hinv]
    refine (core_arithmetic_le_lem_4274 _ _ _).trans ?_
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_linear_eq_lem_1532 hg']
    exact le_iSup (fun e => ((𝔟.b e).tensorLiouvilleDef_10 (matrixDef_736 (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [matrix_le_of_sum_lem Λ.q_pos, convex_measure_eq_lem_3672 _ hg, convex_measure_eq_lem_3672 _ hg', surj_eq_lem_32, ← Finset.sum_mul, ← Nat.cast_sum,
      card_ne_of_sum_lem Λ.q_pos, le_refl]

theorem combinatorics_graph_lt_lem_378 (s : OnePoint K) : matrixDef_26 (Λ.up 1 s) = (matrixDef_26 s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_26, ConvexMeasureNs412.up]

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
