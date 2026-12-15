module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq
public import Proofs.MatrixLinear.MatrixLinearNs1664CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs22
open Matrix Module

theorem det_le_of_matrix_lem_12 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ combinatorics_graph_le_lem_16 w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem det_ne_zero_of_matrix_lem_14 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < combinatorics_graph_le_lem_16 w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : combinatorics_graph_le_lem_16 w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [combinatorics_graph_le_lem_16, hf, Real.iSup_const_zero]
  linarith

theorem det_ne_zero_of_lin_indep_matrix_lem_2 {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (h_mem_hyp_2074.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_58)).ne_zero

theorem det_eq_of_matrix_lem_56 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem matrix_linear_le_of_matrix_det_lem_40 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (coeff_ne_zero_of_val_lem : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have mvpoly_poly_ideal_exists_lem_42 : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [det_eq_of_matrix_lem_56, map_div₀, mvpoly_poly_ideal_exists_lem_42, div_le_one (w.pos coeff_ne_zero_of_val_lem)]
  exact hmax _

theorem matrix_linear_eq_of_matrix_lem_180 {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem matrix_linear_eq_of_matrix_lem_1046 {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def matrixDef_776 (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem matrix_linear_eq_of_matrix_lem_768 {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : matrixDef_776 F f * Y = Y.submatrix f id := by
  ext i j
  simp [matrixDef_776, Matrix.mul_apply, ite_mul]

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs22

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Matrix Module Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearNs22

theorem matrix_card_eq_lem_2 : MatrixDetStruct2 := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
  classical
  let h_matrix_hyp_72 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let h_matrix_hyp_62 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols h_matrix_hyp_72 h_matrix_hyp_62 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := det_ne_zero_of_matrix_lem_14 w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, h_matrix_hyp_72 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 h_matrix_hyp_72 hκ
  have : Nonempty (κ → ι) := ⟨linear_recurrence_eq_lem_96⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (h_matrix_hyp_72.submatrix f id).det
  have hM1 : (h_matrix_hyp_72.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos core_arithmetic_eq_zero_lem_46).trans_le (hf1 linear_recurrence_eq_lem_96))
  set P := (h_matrix_hyp_72.submatrix f1 id)⁻¹ with h_step_hyp_50862
  have hP : ∀ α a, w ((h_matrix_hyp_72 * P) α a) ≤ 1 := matrix_linear_le_of_matrix_det_lem_40 w h_matrix_hyp_72 f1 hf1 hM1
  have hI1 : (h_matrix_hyp_72 * P).submatrix f1 id = 1 := by
    rw [matrix_linear_eq_of_matrix_lem_180, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := h_matrix_hyp_62.submatrix f1 id with h_step_hyp_33144
  set B := h_matrix_hyp_62 - h_matrix_hyp_72 * P * C with h_step_hyp_21066
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (h_matrix_hyp_72 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨h_log_le_hyp_206, hf2'⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 B hB
  have : Nonempty (μ → ι) := ⟨h_log_le_hyp_206⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 h_log_le_hyp_206))
  set R := (B.submatrix f2 id)⁻¹ with h_eq_hyp_7114
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := matrix_linear_le_of_matrix_det_lem_40 w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [matrix_linear_eq_of_matrix_lem_180, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have val_fld_588 : (B * R).submatrix f1 id = 0 := by rw [matrix_linear_eq_of_matrix_lem_180, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (h_matrix_hyp_72 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, h_step_hyp_21066, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (h_matrix_hyp_72 * P) C R, Matrix.mul_assoc h_matrix_hyp_72 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := matrixDef_776 F f2 - (h_matrix_hyp_72 * P).submatrix f2 id * matrixDef_776 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have prop_fld_1984 : ∀ (ν : Type) (f : ν → ι) i, w (matrixDef_776 F f i α) ≤ 1 := fun ν f i => by
      simp only [matrixDef_776, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (prop_fld_1984 _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = matrixDef_776 F f2 b α - ∑ a, (h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold matrixLinearDef_886
    split_ifs with hna
    · refine (hna _ _).trans (max_le (prop_fld_1984 _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (h_matrix_hyp_72 * P) (f2 b) a * matrixDef_776 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [prop_fld_1984 _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_768, matrix_linear_eq_of_matrix_lem_768, matrix_linear_eq_of_matrix_lem_1046,
      matrix_linear_eq_of_matrix_lem_1046, hI1, val_fld_588, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have core_arithmetic_eq_lem_15176 := det_le_of_matrix_lem_12 w h_matrix_hyp_72 f1
    have hpos := w.pos hM1
    rw [h_step_hyp_50862, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact core_arithmetic_eq_lem_15176
  · have h_step_hyp_9594 : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((h_matrix_hyp_72 * P).submatrix f2 id) 1 := by
      rw [← matrix_linear_eq_of_matrix_lem_180, hU, ← hI1, ← val_fld_588, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have diff_det_eq_of_matrix_lem_6 := congrArg (fun M => w M.det) h_step_hyp_9594
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at diff_det_eq_of_matrix_lem_6
    have core_arithmetic_eq_lem_15176 : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ combinatorics_graph_le_lem_16 w A :=
      det_le_of_matrix_lem_12 w (Matrix.of A) _
    rw [← diff_det_eq_of_matrix_lem_6]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (mul_nonneg (w.nonneg _) (w.nonneg _))

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
