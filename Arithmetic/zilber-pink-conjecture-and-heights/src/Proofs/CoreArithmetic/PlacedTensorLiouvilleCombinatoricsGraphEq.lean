module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart5
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMvpolyPolySuppPart2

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

theorem combinatorics_graph_eq_of_sum_lem_20 (e : ℕ) : matrixLinearDef_900 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, matrixLinearDef_900 (𝔟.b (mvpolyPolySuppDef Λ.q r e)) :=
  matrix_le_of_sum_lem Λ.q_pos 𝔟.b e

theorem combinatorics_graph_eq_lem_5400 (e : ℕ) :
    matrixLinearDef_900 ((𝔟.pull Λ).b (e + 1)) - matrixLinearDef_900 ((𝔟.pull Λ).b e) = matrixLinearDef_900 (𝔟.b (e / Λ.q + 1)) - matrixLinearDef_900 (𝔟.b (e / Λ.q)) := by
  rw [combinatorics_graph_eq_of_sum_lem_20, combinatorics_graph_eq_of_sum_lem_20, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (core_arithmetic_ne_lem_214 Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(core_arithmetic_ne_lem_214 Λ.q_pos r e).2 hr, sub_self]

theorem surj_eq_lem_32 : (𝔟.pull Λ).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold MatrixLinearNs1896.artinGaloisDef_56
  simp only [combinatorics_graph_eq_lem_5400]
  exact hs.iSup_comp fun m => matrixLinearDef_900 (𝔟.b (m + 1)) - matrixLinearDef_900 (𝔟.b m)

theorem combinatorics_graph_eq_lem_4774 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).artinGaloisDef_56 - matrixLinearDef_900 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.artinGaloisDef_56 - matrixLinearDef_900 (𝔟.b m)) := by
  rw [surj_eq_lem_32, combinatorics_graph_eq_of_sum_lem_20, Finset.sum_congr rfl fun r _ => by rw [core_arithmetic_eq_lem_15738 r.2 m]]
  simp
  ring

theorem combinatorics_graph_iff_lem_120 : (𝔟.pull Λ).ConvexMeasureNs128 ↔ 𝔟.ConvexMeasureNs128 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← combinatorics_graph_eq_lem_4774]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).convex_measure_eq_of_mono_lem_38 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (combinatorics_graph_eq_lem_4774 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem combinatorics_graph_eq_lem_660 : (𝔟.pull Λ).matrix_linear_le_lem_12 = Λ.q * 𝔟.matrix_linear_le_lem_12 := by
  by_cases h : 𝔟.ConvexMeasureNs128
  · exact tendsto_nhds_unique ((((combinatorics_graph_iff_lem_120 𝔟 Λ).2 h).tendsto_prop_of_matrix_lem.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (combinatorics_graph_eq_lem_4774 𝔟 Λ))
      (h.tendsto_prop_of_matrix_lem.const_mul _)
  · unfold MatrixLinearNs1896.matrix_linear_le_lem_12
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (combinatorics_graph_iff_lem_120 𝔟 Λ).1 h), mul_zero]

theorem combinatorics_graph_eq_lem_5170 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (matrixDef_770 p e).submatrix id (IsArtinGaloisLtPred2 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (mvpolyPolySuppDef Λ.q r e - 1))) • matrixDef_770 (Λ.φ p.1, Λ.φ p.2) (mvpolyPolySuppDef Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < mvpolyPolySuppDef Λ.q r e := j.2
  have hlast : Λ.q * (mvpolyPolySuppDef Λ.q r e - 1) + r < e := (core_arithmetic_iff_lem_1008 r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (mvpolyPolySuppDef Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (mvpolyPolySuppDef Λ.q r e - 1)) + Λ.q * (mvpolyPolySuppDef Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, matrixDef_770, IsArtinGaloisLtPred2, Matrix.smul_apply, smul_eq_mul, Λ.det_deriv_iff_lem]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem matrix_eq_lem_2380 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).convex_measure_eq_lem_120 p = 𝔟.convex_measure_eq_lem_120 (Λ.φ p.1, Λ.φ p.2) := by
  refine matrix_linear_eq_lem_3872 ?_ (le_of_eq (by rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ (core_arithmetic_ne_zero_lem_720 Λ hp), surj_eq_lem_32]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from sum_lt_lem_6 𝔟.b e]
  refine matrix_linear_le_of_matrix_lem_68 (core_arithmetic_eq_of_bij_lem_2 Λ.q_pos e) fun r => ?_
  rw [combinatorics_graph_eq_lem_5170]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem matrix_coeff_eq_lem_20 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrixMatrixDef_274 g i ^ Λ.q = expand K Λ.q (matrixMatrixDef_274 (g.map Λ.φ) i) := by
  simpa [matrixMatrixDef_274] using core_arithmetic_eq_lem_20020 Λ _ _

theorem matrix_coeff_eq_lem_22 (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * matrixDef_736 g (Λ.q * m)).submatrix (IsArtinGaloisLtPred2 n r') (IsArtinGaloisLtPred2 _ r) =
      (matrixMatrixDef_274 g 0 ^ (r : ℕ) * matrixMatrixDef_274 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (mvpolyPolySuppDef Λ.q r' n) (mvpolyPolySuppDef Λ.q r (Λ.q * m)) * matrixDef_736 (g.map Λ.φ) (mvpolyPolySuppDef Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : mvpolyPolySuppDef Λ.q r (Λ.q * m) = m := core_arithmetic_eq_lem_15738 r.2 m
  have IsPolyCoeffNatDegLePred6 : (matrixMatrixDef_274 g 0 ^ (r : ℕ) * matrixMatrixDef_274 g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (matrix_nat_deg_le_lem_12 ..))
      (natDegree_pow_le_of_le _ (matrix_nat_deg_le_lem_12 ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (mvpolyPolySuppDef Λ.q r (Λ.q * m)),
      matrixMatrixDef_274 g 0 ^ (Λ.q * (j : ℕ) + r) * matrixMatrixDef_274 g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (matrixMatrixDef_274 g 0 ^ (r : ℕ) * matrixMatrixDef_274 g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (matrixMatrixDef_274 (g.map Λ.φ) 0 ^ (j : ℕ) * matrixMatrixDef_274 (g.map Λ.φ) 1 ^ (mvpolyPolySuppDef Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : mvpolyPolySuppDef Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← matrix_coeff_eq_lem_20]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [matrix_linear_eq_lem_4592, matrix_linear_eq_lem_4592]
  exact coeff_eq_of_nat_deg_lem_44 IsPolyCoeffNatDegLePred6 hf n r'

theorem combinatorics_graph_eq_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).mvpoly_poly_ideal_eq_zero_lem_10 g n = ConvexMeasureNs1988.pull Λ.q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (g.map Λ.φ)) n := by
  have h_det_ne_zero_hyp_48 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine matrix_linear_eq_lem_3872 ?_ (le_of_eq ?_)
  · rw [sum_lt_lem_6]
    refine iSup_le fun e => ?_
    refine le_trans (mono_eq_lem_32 (artin_galois_eq_lem_7100 (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).tensorLiouvilleDef_10 (matrixDef_736 g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [matrix_linear_eq_lem_1532 hg, CoreArithmeticNs170.Sub.matrix_eq_lem_46, show (𝔟.pull Λ).b (Λ.q * e) = _ from sum_lt_lem_6 𝔟.b _]
    refine matrix_linear_le_of_matrix_lem_68 (core_arithmetic_eq_of_bij_lem_2 Λ.q_pos _) fun r => ?_
    refine matrix_linear_le_of_matrix_lem_20 (IsArtinGaloisLtPred2 n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, matrix_coeff_eq_lem_22]
    refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_4274 _ _ _).trans (le_iSup_of_le (mvpolyPolySuppDef Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [matrix_linear_eq_lem_1532 h_det_ne_zero_hyp_48, CoreArithmeticNs170.Sub.matrix_eq_lem_46, hinv]
  · rw [matrix_le_of_sum_lem Λ.q_pos, convex_measure_eq_lem_3672 _ hg, surj_eq_lem_32]
    simp only [convex_measure_eq_lem_3672 𝔟 h_det_ne_zero_hyp_48, ← Finset.sum_mul, ← Nat.cast_sum, card_ne_of_sum_lem Λ.q_pos]

theorem combinatorics_graph_lt_lem_378 (s : OnePoint K) : matrixDef_26 (Λ.up 1 s) = (matrixDef_26 s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixDef_26, ConvexMeasureNs412.up]

end MatrixLinearNs254
end ConvexMeasureNs2026
end PlacedTensorLiouville
