module
public import Proofs.NumberField.NumberFieldMvpolyMatrix105
public import Proofs.Matrix.MatrixDetSum

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open Function Matrix AuxNs3151 AuxNs3151.AuxNs963 AuxNs3151.AuxNs963.AuxNs1834

namespace AuxNs4847

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem ne_zero_of_lin_indep_lem_9 [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, matrixDetDef_6 z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, h_step_26873, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at h_step_26873
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind h_step_26873.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (matrixDef_53 z y (a ∘ e)).col := hind.comp e e.injective
  rw [← det_eq_lem_45, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem prod_eq_lem_34 (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    matrixDetDef_6 (fun l => z l / μ l) (fun k l => y k l / μ l) I = matrixDetDef_6 z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [matrixDetDef_6, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem matrix_det_le_lem_13 [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : matrixDetDef_6 z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (matrixDetDef_6 z y I) := by
  classical
  obtain ⟨I₁, h_step_24772, hI₁⟩ := aux_ne_zero_lem_489 z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, h_step_24772⟩⟩
  obtain ⟨⟨I, h_step_7938⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (matrixDetDef_6 z y J)
  have hpos : 0 < v (matrixDetDef_6 z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, h_step_24772⟩)
  have hI : matrixDetDef_6 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (matrixDef_53 z y I)⁻¹ j.succ k.succ, fun j => (matrixDef_53 z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have aux_sym_10077 : ∑ k, (Matrix.of fun j k : Fin q => (matrixDef_53 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (matrixDef_53 z y I)⁻¹ j.succ 0 * z l =
        ((matrixDef_53 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [aux_sym_10077, aux_lem_18533 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, h_step_7938]⟩
  · have aux_sym_6395 := matrix_det_eq_lem_98 (matrixDef_53 z y I) (by rwa [det_eq_lem_45])
    have h_step_4763 : matrixDef_53 z y I 0 0 = z b := by simp [matrixDef_53, h_step_7938]
    rw [det_eq_lem_45, h_step_4763] at aux_sym_6395
    rw [← aux_sym_6395, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (matrixDetDef_6 z y J)).bddAbove I) (v.nonneg _)

end AuxNs4847

open AuxNs4847

theorem aux_lem_25908 : AuxNs4847 := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : matrixDetDef_6 (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := ne_zero_of_lin_indep_lem_9 z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, prod_eq_lem_34]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, aux_sym_6395⟩ := matrix_det_le_lem_13 v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at aux_sym_6395
    simpa only [prod_eq_lem_34, map_div₀, map_prod] using aux_sym_6395

end aux_sym_5167.AuxNs409.AuxNs952
