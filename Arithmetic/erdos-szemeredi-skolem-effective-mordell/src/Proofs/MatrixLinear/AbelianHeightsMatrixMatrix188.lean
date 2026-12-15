module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix CoreArithmeticNs3868

private def matrixMatrixDef_188 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem sum_eq_of_matrix_lem_246 {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ matrixMatrixDef_188 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, matrixMatrixDef_188, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem sum_eq_of_matrix_lem_226 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ matrixMatrixDef_188 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [sum_eq_of_matrix_lem_246]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem det_eq_of_matrix_lem_220 {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (matrixMatrixDef_188 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have h_le_hyp_12380 : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have h_eq_hyp_5348 : L.det = 1 := by
    rw [det_of_isLowerTriangular L h_le_hyp_12380]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have h_step_hyp_25244 : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, h_eq_hyp_5348, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [h_step_hyp_25244]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [h_step_hyp_25244]
  · congr 1
    ext j k
    simp [h_step_hyp_25244, matrixMatrixDef_188, hs]
    ring

private theorem matrix_linear_prop_of_matrix_lem_138 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (matrixMatrixDef_188 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, matrixMatrixDef_188, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have core_arithmetic_eq_lem_15176 : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos core_arithmetic_eq_lem_15176
    rw [star_trivial, sum_eq_of_matrix_lem_226 hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def matrixMatrixDef_104 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem det_eq_of_matrix_lem_24 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (matrixMatrixDef_104 r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [matrixMatrixDef_104, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem matrix_linear_eq_of_matrix_lem_626 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (matrixMatrixDef_104 r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [matrixMatrixDef_104]

private theorem matrix_linear_eq_of_matrix_lem_652 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (matrixMatrixDef_104 r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [matrixMatrixDef_104]

private theorem matrix_det_le_lem_32 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        matrixMatrixDef_266 Y U 0 0 ≤ matrixMatrixDef_266 Y V k k := by
  classical
  obtain ⟨K, hK⟩ := abs_le_of_matrix_lem_38 hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      matrixMatrixDef_266 Y V k k = f (fun i ↦ V i k) := fun V k ↦ matrix_linear_eq_of_matrix_lem_74 Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v core_arithmetic_eq_lem_15176 ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v core_arithmetic_eq_lem_15176.2 i), fun i ↦ le_of_abs_le (hK v core_arithmetic_eq_lem_15176.2 i)⟩
  have h1 : matrixMatrixDef_266 Y 1 0 0 = Y 0 0 := by simp [matrixMatrixDef_266]
  have coeff_ne_zero_of_val_lem : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, artin_galois_exists_of_submodule_matrix_lem⟩ := hT.toFinset.exists_min_image f coeff_ne_zero_of_val_lem
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, h_step_hyp_53970, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ h_step_hyp_53970
    simp
  · have h0 : matrixMatrixDef_266 Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [matrix_linear_eq_of_matrix_lem_132, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases core_arithmetic_eq_lem_15176 : f (fun i ↦ V i k) ≤ Y 0 0
    · exact artin_galois_exists_of_submodule_matrix_lem _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, core_arithmetic_eq_lem_15176⟩)
    · exact hle.trans (le_of_not_ge core_arithmetic_eq_lem_15176)

private theorem matrix_det_prod_le_lem_12 {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, matrixMatrixDef_266 S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, matrixMatrixDef_266 Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, artin_galois_exists_of_submodule_matrix_lem⟩ := matrix_det_le_lem_32 hY
  set Y₁ := matrixMatrixDef_266 Y U₁ with h_step_hyp_58472
  have h_eq_hyp_166 : Y₁.PosDef := matrix_linear_prop_of_matrix_det_lem_4 hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h_eq_hyp_166.isHermitian.eq
  set a := Y₁ 0 0 with h_step_hyp_7092
  have ha : 0 < a := h_eq_hyp_166.diag_pos
  set S := matrixMatrixDef_188 Y₁ with h_step_hyp_43226
  have hS : S.PosDef := matrix_linear_prop_of_matrix_lem_138 h_eq_hyp_166
  obtain ⟨W, hW, mvpoly_poly_tot_deg_le_lem_206⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := matrixMatrixDef_104 r W with h_step_hyp_56340
  have hV : IsUnit V.det := by rw [h_step_hyp_56340, det_eq_of_matrix_lem_24]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have h_step_hyp_9926 : matrixMatrixDef_266 Y (U₁ * V) = matrixMatrixDef_266 Y₁ V := matrix_linear_eq_of_matrix_lem_102 Y U₁ V
  have h0 : matrixMatrixDef_266 Y₁ V 0 0 = a := by
    rw [matrix_linear_eq_of_matrix_lem_74, matrix_linear_eq_of_matrix_lem_626, sum_eq_of_matrix_lem_226 hsymm ha.ne']
    simp [h_step_hyp_7092]
  have hsucc : ∀ j, matrixMatrixDef_266 Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + matrixMatrixDef_266 S W j j := by
    intro j
    rw [matrix_linear_eq_of_matrix_lem_74, matrix_linear_eq_of_matrix_lem_652, sum_eq_of_matrix_lem_226 hsymm ha.ne',
      matrix_linear_eq_of_matrix_lem_74]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < matrixMatrixDef_266 S W j j := fun j ↦ (matrix_linear_prop_of_matrix_det_lem_4 hS hW).diag_pos
  have hdiag : ∀ j, matrixMatrixDef_266 Y₁ V j.succ j.succ ≤ 4 / 3 * matrixMatrixDef_266 S W j j := by
    intro j
    have hm := artin_galois_exists_of_submodule_matrix_lem (U₁ * V) hUV j.succ
    rw [h_step_hyp_9926, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have h_step_hyp_58194 : ∀ j : Fin g, 0 ≤ matrixMatrixDef_266 Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [h_step_hyp_9926, Fin.prod_univ_succ, h0]
  have h_det_hyp_46 : Y.det = a * S.det := by
    rw [← det_eq_of_matrix_lem_78 Y hU₁, ← h_step_hyp_58472, det_eq_of_matrix_lem_220 hsymm ha.ne']
  have hle : ∏ j : Fin g, matrixMatrixDef_266 Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, matrixMatrixDef_266 Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * matrixMatrixDef_266 S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ h_step_hyp_58194 j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, matrixMatrixDef_266 S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [h_det_hyp_46]
  calc a * ∏ j : Fin g, matrixMatrixDef_266 Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring


private theorem matrix_linear_eq_lem_6216 (g : ℕ) :
    (g + 1) * (g + 1 - 1) / 2 = g + g * (g - 1) / 2 := by
  rw [Nat.add_sub_cancel]
  cases g with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ two_pos]
    omega

private theorem matrix_linear_eq_lem_11660 (g : ℕ) :
    matrixLinearDef_464 (g + 1) = (4 / 3) ^ g * matrixLinearDef_464 g := by
  rw [matrixLinearDef_464, matrixLinearDef_464, matrix_linear_eq_lem_6216, pow_add]

theorem abs_eq_lem_1164 : IsMatrixLinearEqPred392 := by
  intro g
  refine ⟨by unfold matrixLinearDef_464; positivity, ?_⟩
  induction g with
  | zero => exact fun Y _ ↦ ⟨1, by simp, by simp [matrixLinearDef_464]⟩
  | succ g ih =>
    intro Y hY
    rw [matrix_linear_eq_lem_11660]
    exact matrix_det_prod_le_lem_12 ih hY

end Arithmetic2.AbelianHeights

