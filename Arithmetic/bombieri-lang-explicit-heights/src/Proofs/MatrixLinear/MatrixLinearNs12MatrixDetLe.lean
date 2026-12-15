module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
import Proofs.CombinatoricsGraph.CoreArithmeticNs190PolynomialRingsLe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.CoreArithmeticNs190

variable {G G' : ℕ → ℕ}

private theorem matrix_det_le_of_sum_lem (pivot : MatrixStruct98 G) (ι κ μ τ : Type) [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ) (hA : 0 < combinatorics_graph_le_lem_16 w A) (hC : 0 ≤ C)
    (hc : ∀ b t, w (c b t) ≤ C) (h_step_hyp_14332 : ∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) :
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ≤
      matrixLinearDef_886 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ * combinatorics_graph_le_lem_16 w A := by
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have val_fld_4704 : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, h_step_hyp_14332]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x =
      (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have h_eq_hyp_322 : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, val_fld_4704]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h_step_hyp_19186 : ∀ b a, (Θ * R) b a =
      ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun h_eq_hyp_322 b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have h_step_hyp_1538 : ∀ b a, w ((Θ * R) b a) ≤ matrixLinearDef_886 w (Fintype.card τ) * C := by
    intro b a
    rw [h_step_hyp_19186]
    have := card_sum_le_lem_110 w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact det_card_le_of_matrix_prod_lem w _ (mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)) hC) h_step_hyp_1538
  have h2 : combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det ≤ matrixLinearDef_886 w (Fintype.card κ).factorial :=
    det_card_le_of_matrix_lem_20 w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := matrix_det_card_le_lem_14 w A
  have hV1 := matrix_det_card_le_lem_14 w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)) hC) _)
  have hconst : matrixLinearDef_886 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * C) ^ Fintype.card μ *
        matrixLinearDef_886 w (Fintype.card κ).factorial := by
    rw [← tensor_liouville_le_lem_68, ← tensor_liouville_le_lem_68, ← card_sum_le_lem_48, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl)
      ≤ w Θ.det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * (combinatorics_graph_le_lem_16 w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det) * combinatorics_graph_le_lem_16 w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

private theorem matrix_det_sum_eq_lem_14 (pivot : MatrixStruct98 G) (ι κ μ τ : Type) [Fintype ι]
    [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F]
    (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F) (l r : τ → ι) (hA : 0 < combinatorics_graph_le_lem_16 w A)
    (hc : ∀ t, w (c t) ≤ 1)
    (h_integral_hyp_2 : ∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧
      ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) :
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 ≤
      matrixLinearDef_886 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * combinatorics_graph_le_lem_16 w A ^ 2 := by
  classical
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set B : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hB
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with h_step_hyp_7584
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 B := by
    ext (a | a) (b | b) <;> simp [hentry, h_integral_hyp_2, hB, hL, hL']
  have hB' : (L * U).transpose * Matrix.diagonal c * (L' * U) =
      Matrix.fromBlocks 0 0 0 (R.transpose * B * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, h_step_hyp_7584, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have h_step_hyp_44254 : ∀ a b, (R.transpose * B * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hB' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have h_step_hyp_1538 : ∀ a b, w ((R.transpose * B * R) a b) ≤ matrixLinearDef_886 w (Fintype.card τ) * 1 := by
    intro a b
    rw [h_step_hyp_44254]
    have := card_sum_le_lem_110 w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w B.det * w R.det ^ 2 ≤
      matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := det_card_le_of_matrix_prod_lem w _ (mul_nonneg (polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)) zero_le_one) h_step_hyp_1538
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w B.det * w R.det ^ 2 = w R.det * w B.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det ≤ matrixLinearDef_886 w (Fintype.card κ).factorial :=
    det_card_le_of_matrix_lem_20 w _ P fun α a => by
      simpa [h_step_hyp_7584, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV1 := matrix_det_card_le_lem_14 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : matrixLinearDef_886 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      matrixLinearDef_886 w (Fintype.card μ).factorial * (matrixLinearDef_886 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        matrixLinearDef_886 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← tensor_liouville_le_lem_68, ← tensor_liouville_le_lem_68, ← card_sum_le_lem_48, ← card_sum_le_lem_48]; ring
  rw [hconst]
  calc w B.det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2
      ≤ w B.det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 * (combinatorics_graph_le_lem_16 w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w B.det * w R.det ^ 2) * (combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det) ^ 2 * combinatorics_graph_le_lem_16 w A ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

private theorem matrix_linear_prop_of_sum_lem_72 (pivot : MatrixStruct98 G) (ι ι' κ κ' μ : Type) [Fintype ι]
    [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F)
    (j : ι → ι') (m : κ → κ' → F) (hA : 0 < combinatorics_graph_le_lem_16 w A) (hA' : 0 < combinatorics_graph_le_lem_16 w A')
    (hl : ∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a')
    (hr : ∀ α b, A' (j α) (.inr b) = A α (.inr b)) :
    combinatorics_graph_le_lem_16 w A * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl) ≤
      matrixLinearDef_886 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
        (Fintype.card ι : ℝ) ^ Fintype.card μ) *
        (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
        (Fintype.card (κ ⊕ μ)).factorial) * (combinatorics_graph_le_lem_16 w A' * combinatorics_graph_le_lem_16 w fun α => A α ∘ .inl) := by
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := pivot ι κ μ F w A hA
  set h_matrix_hyp_58 : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with h_le_hyp_14848
  set h_matrix_hyp_40 : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols h_matrix_hyp_58 h_matrix_hyp_40 := by
    ext b (a | a) <;> simp [h_le_hyp_14848, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols h_matrix_hyp_58 h_matrix_hyp_40 * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have h_step_hyp_15638 : h_matrix_hyp_58 * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have h_det_hyp_38 : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have val_fld_2864 : h_matrix_hyp_58 = 0 :=
    calc h_matrix_hyp_58 = h_matrix_hyp_58 * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h_det_hyp_38), Matrix.mul_one]
      _ = 0 := by rw [h_step_hyp_15638, Matrix.zero_mul]
  have hTR : h_matrix_hyp_40 * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [val_fld_2864] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have diff_det_eq_of_matrix_lem_6 : w h_matrix_hyp_40.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have h_step_hyp_14332 : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun val_fld_2864 b) a
      simpa [h_le_hyp_14848] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ matrixLinearDef_886 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) :=
    polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)
  have hf := matrix_det_le_of_sum_lem pivot ι' κ' μ ι F w A' c j _ hA' hC hc h_step_hyp_14332
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = h_matrix_hyp_40 := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := det_card_le_of_matrix_lem_20 w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := matrix_det_card_le_lem_14 w A
  have hV1 := matrix_det_card_le_lem_14 w (fun α => A α ∘ .inl)
  have hV1' := matrix_det_card_le_lem_14 w (fun α => A' α ∘ .inl)
  have val_fld_3972 : 0 ≤ matrixLinearDef_886 w (Fintype.card (κ ⊕ μ)).factorial := polynomial_rings_le_lem_1194 w (Nat.cast_nonneg _)
  have h_step_hyp_47260 : combinatorics_graph_le_lem_16 w A * w R.det ≤
      matrixLinearDef_886 w (Fintype.card (κ ⊕ μ)).factorial * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) :=
    calc combinatorics_graph_le_lem_16 w A * w R.det ≤ combinatorics_graph_le_lem_16 w A * w R.det * (combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = combinatorics_graph_le_lem_16 w A * (w P.det * w R.det) * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  have hconst : ∀ a b d : ℝ, matrixLinearDef_886 w (a * b ^ Fintype.card μ * d) =
      matrixLinearDef_886 w a * matrixLinearDef_886 w b ^ Fintype.card μ * matrixLinearDef_886 w d := fun a b d => by
    rw [card_sum_le_lem_48, tensor_liouville_le_lem_68, tensor_liouville_le_lem_68]
  calc combinatorics_graph_le_lem_16 w A * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl)
      = combinatorics_graph_le_lem_16 w A * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl) * (w h_matrix_hyp_40.det * w R.det) := by rw [diff_det_eq_of_matrix_lem_6, mul_one]
    _ = (combinatorics_graph_le_lem_16 w A * w R.det) * (w h_matrix_hyp_40.det * combinatorics_graph_le_lem_16 w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (matrixLinearDef_886 w (Fintype.card (κ ⊕ μ)).factorial * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl)) *
          (matrixLinearDef_886 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
            (Fintype.card ι : ℝ) ^ Fintype.card μ)) *
            matrixLinearDef_886 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
            combinatorics_graph_le_lem_16 w A') :=
        mul_le_mul h_step_hyp_47260 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg val_fld_3972 hV1)
    _ = _ := by rw [hconst]; ring

private theorem matrix_linear_le_lem_1158 (hG : Lift G G') (i k m t : ℕ) :
    k.factorial * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_62 hm) (h.artin_galois_le_of_nat_deg_lem ht hm)
  have h2 : k.factorial ≤ G^[2] (i + k + m + t) := h.up (h.core_arithmetic_le_lem_62 hk) (by norm_num)
  exact hG.le (h.tensor_liouville_le_lem_8 h2 h1) (by norm_num)

private theorem matrix_linear_le_lem_74 (hG : Lift G G') (i k m t : ℕ) :
    k.factorial ^ 2 * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_62 hm) (h.artin_galois_le_of_nat_deg_lem ht hm)
  have h2 : k.factorial * k.factorial ≤ G^[2] (i + k + m + t) :=
    h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_62 hk) (h.core_arithmetic_le_lem_62 hk)
  rw [sq]
  exact hG.le (h.tensor_liouville_le_lem_8 h2 h1) (by norm_num)

private theorem matrix_linear_le_lem_614 (hG : Lift G G') (i i' k k' m : ℕ) :
    k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m * (k + m).factorial ≤
      G' (i + i' + k + k' + m) := by
  have h := hG.1
  have hk' : k' ≤ G^[0] (i + i' + k + k' + m) := by show k' ≤ i + i' + k + k' + m; omega
  have hm : m ≤ G^[0] (i + i' + k + k' + m) := by show m ≤ i + i' + k + k' + m; omega
  have hi : i ≤ G^[0] (i + i' + k + k' + m) := by show i ≤ i + i' + k + k' + m; omega
  have artin_galois_eq_lem_8704 : k + m ≤ G^[0] (i + i' + k + k' + m) := by show k + m ≤ i + i' + k + k' + m; omega
  have h_le_hyp_3666 : i + k + m ≤ G^[0] (i + i' + k + k' + m) := by
    show i + k + m ≤ i + i' + k + k' + m; omega
  have a1 : m.factorial * i ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_62 hm) (h.artin_galois_le_of_nat_deg_lem hi hm)
  have a2 : k'.factorial * (m.factorial * i ^ m) ≤ G^[3] (i + i' + k + k' + m) :=
    h.tensor_liouville_le_lem_8 (h.up (h.core_arithmetic_le_lem_62 hk') (by norm_num)) a1
  have a3 : G (i + k + m) ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.artin_galois_le_of_nat_deg_lem (h.abelian_heights_le_lem_2 h_le_hyp_3666) (h.up hm (by norm_num))
  have polynomial_rings_le_lem_1128 : k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m ≤ G^[4] (i + i' + k + k' + m) :=
    h.tensor_liouville_le_lem_8 a2 (h.up a3 (by norm_num))
  exact hG.le (h.tensor_liouville_le_lem_8 polynomial_rings_le_lem_1128 (h.up (h.core_arithmetic_le_lem_62 artin_galois_eq_lem_8704) (by norm_num))) (by norm_num)

theorem matrix_linear_eq_lem_6064 : IsMatrixLinearEqPred732 := by
  intro G G' hG pivot
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l hA hc h_step_hyp_14332
    have hb := matrix_det_le_of_sum_lem pivot ι κ μ τ F w A c l 1 hA zero_le_one hc h_step_hyp_14332
    rw [one_pow, mul_one] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1970 w ?_) (matrix_det_card_le_lem_14 w A))
    exact_mod_cast matrix_linear_le_lem_1158 hG _ _ _ _
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l r hA hc h_integral_hyp_2
    refine (matrix_det_sum_eq_lem_14 pivot ι κ μ τ F w A c l r hA hc h_integral_hyp_2).trans
      (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1970 w ?_) (sq_nonneg _))
    exact_mod_cast matrix_linear_le_lem_74 hG _ _ _ _
  · intro ι ι' κ κ' μ _ _ _ _ _ _ _ _ F _ w A A' j m hA hA' hl hr
    refine (matrix_linear_prop_of_sum_lem_72 pivot ι ι' κ κ' μ F w A A' j m hA hA' hl hr).trans
      (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1970 w ?_)
        (mul_nonneg (matrix_det_card_le_lem_14 w _) (matrix_det_card_le_lem_14 w _)))
    rw [Fintype.card_sum]
    exact_mod_cast matrix_linear_le_lem_614 hG _ _ _ _ _

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
