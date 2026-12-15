module
public import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472
public import Proofs.MatrixLinear.MatrixLinearNs326MatrixDet22

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open Function Matrix AmpleCotangent AmpleCotangent.MatrixLinearNs326 AmpleCotangent.MatrixLinearNs326.MatrixLinearNs724

namespace MatrixLinearNs1950

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem matrix_linear_exists_of_lin_indep_lem_10 [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, matrixDetDef_16 z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, h_mem_hyp_2074, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at h_mem_hyp_2074
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind h_mem_hyp_2074.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (matrixDetDef_22 z y (a ∘ e)).col := hind.comp e e.injective
  rw [← det_eq_lem_224, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem prod_eq_lem_120 (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    matrixDetDef_16 (fun l => z l / μ l) (fun k l => y k l / μ l) I = matrixDetDef_16 z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [matrixDetDef_16, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem matrix_det_sum_exists_lem [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : matrixDetDef_16 z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (matrixDetDef_16 z y I) := by
  classical
  obtain ⟨I₁, h_step_hyp_28028, hI₁⟩ := matrix_linear_ne_zero_lem_376 z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, h_step_hyp_28028⟩⟩
  obtain ⟨⟨I, h_le_hyp_2164⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (matrixDetDef_16 z y J)
  have hpos : 0 < v (matrixDetDef_16 z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, h_step_hyp_28028⟩)
  have hI : matrixDetDef_16 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixDetDef_22 z y I)⁻¹ j.succ k.succ, fun j => (matrixDetDef_22 z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have artin_galois_le_lem_3434 : ∑ k, (Matrix.of fun j k : Fin q => (matrixDetDef_22 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixDetDef_22 z y I)⁻¹ j.succ 0 * z l =
        ((matrixDetDef_22 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [artin_galois_le_lem_3434, matrix_linear_eq_lem_7878 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_le_hyp_2164]⟩
  · have diff_det_eq_of_matrix_lem_6 := matrix_det_eq_lem_292 (matrixDetDef_22 z y I) (by rwa [det_eq_lem_224])
    have h_det_hyp_6 : matrixDetDef_22 z y I 0 0 = z b := by simp [matrixDetDef_22, h_le_hyp_2164]
    rw [det_eq_lem_224, h_det_hyp_6] at diff_det_eq_of_matrix_lem_6
    rw [← diff_det_eq_of_matrix_lem_6, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (matrixDetDef_16 z y J)).bddAbove I) (v.nonneg _)

end MatrixLinearNs1950

open MatrixLinearNs1950

theorem matrix_linear_ne_zero_lem_664 : MatrixLinearNs1950 := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : matrixDetDef_16 (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := matrix_linear_exists_of_lin_indep_lem_10 z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, prod_eq_lem_120]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, diff_det_eq_of_matrix_lem_6⟩ := matrix_det_sum_exists_lem v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at diff_det_eq_of_matrix_lem_6
    simpa only [prod_eq_lem_120, map_div₀, map_prod] using diff_det_eq_of_matrix_lem_6

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
