import Mathlib
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart7

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma matrix_linear_eq_lem_7524 (v : PlacedSiteTensor g ℝ) (X Y : AbelianHeightsNs14 g ℝ) : matrix_linear_exists_lem_20 v (X + Y) = matrix_linear_exists_lem_20 v X + matrix_linear_exists_lem_20 v Y := by
  ext i j
  simp [matrix_linear_exists_lem_20, mul_add, Finset.sum_add_distrib]

private lemma matrix_linear_eq_lem_3224 (v : PlacedSiteTensor g ℝ) (a : ℝ) (X : AbelianHeightsNs14 g ℝ) : matrix_linear_exists_lem_20 v (a • X) = a • matrix_linear_exists_lem_20 v X := by
  ext i j
  simp [matrix_linear_exists_lem_20, Finset.mul_sum, mul_left_comm]

private lemma matrix_eq_lem_448 (v : PlacedSiteTensor g ℝ) (w : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℝ) :
    v *ᵥ w = fun q => matrix_linear_exists_lem_20 v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma matrix_eq_lem_2306 (v : PlacedSiteTensor g ℝ) (w : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = matrix_linear_exists_lem_20 v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma matrix_eq_lem_2184 (M M' : AbelianHeightsNs14 g ℝ) (x y : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma card_le_of_matrix_lem_10 {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma matrix_linear_eq_of_matrix_lem_758 {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma matrix_linear_eq_lem_10706 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) {Z : AbelianHeightsNs14 g ℝ} (IsConvexMeasureExistsPred82 : Z ∈ matrixLinearDef_666 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have matrix_eq_zero_lem_168 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at IsConvexMeasureExistsPred82
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, matrix_eq_zero_lem_168] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma matrix_linear_eq_lem_11080 (e : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℝ) (C : AbelianHeightsNs14 g ℝ) (hC : C * C = -1)
    (matrix_linear_le_lem_250 : ∀ X Y, e (X + Y) = e X + e Y) (supp_deg_mem_lem : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : AbelianHeightsNs14 g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using supp_deg_mem_lem (-1) X
  have key : ∀ M : AbelianHeightsNs14 g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, matrix_linear_le_lem_250, hneg, hneg, supp_deg_mem_lem, hcomm, hcomm, ← sub_eq_add_neg]

private lemma matrix_linear_eq_lem_11380 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) (e : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ matrixLinearDef_666 𝔩, (∀ Z ∈ matrixLinearDef_666 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ matrixLinearDef_666 𝔩) (matrix_linear_eq_lem_6442 : ∀ Y ∈ matrixLinearDef_666 𝔩, e Y = N • Y)
    (h_eq_hyp_1590 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : AbelianHeightsNs14 g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [matrix_linear_eq_lem_10706 h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z IsConvexMeasureExistsPred82 => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          matrix_linear_eq_lem_10706 h IsConvexMeasureExistsPred82]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, h_eq_hyp_1590, h_eq_hyp_1590, matrix_linear_eq_lem_6442 Z IsConvexMeasureExistsPred82, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma matrix_linear_eq_lem_4534 (τ : ArtinGaloisNs1088 g) (hC : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1) (X Y : AbelianHeightsNs14 g ℝ) :
    (Xᵀ * matrixMatrixDef_250 τ * Y * (matrixMatrixDef_250 τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ)).trace := by
  have hinv : (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [matrixMatrixDef_250, neg_mul_neg, show J (Fin g) ℝ * artinGaloisDef_132 τ * (artinGaloisDef_132 τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (artinGaloisDef_132 τ * artinGaloisDef_132 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, matrixMatrixDef_250]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * artinGaloisDef_132 τ) * Y * (artinGaloisDef_132 τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem matrix_linear_le_lem_2248 (val_fld_5668 : coefficientNorm) (val_fld_2330 : MatrixLinearNs992) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ CoreArithmeticNs1418.E 10 R₀ ∧ CoreArithmeticNs1418.MatrixLinearNs1524 g c C := by
  have val_fld_3972 := core_arithmetic_eq_lem_17102
  obtain ⟨c₁, mvpoly_poly_eq_lem_1986, hc₁, h₄⟩ := combinatorics_graph_eq_lem_3918 g c hc R₀ hR hκ hcR
  obtain ⟨c₂, polynomial_rings_eq_lem_4406, hc₂, h₁⟩ := tensor_liouville_eq_lem_382 (artinGaloisDef_1040 g) c₁ hc₁ _ (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)) mvpoly_poly_eq_lem_1986
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at polynomial_rings_eq_lem_4406
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have polynomial_rings_eq_lem_3516 : (min c₁ c₂ ^ 2)⁻¹ ≤ CoreArithmeticNs1418.E 4 R₀ := CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 3) hR (by
    have := CoreArithmeticNs1418.abs_le_lem_1526 (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 3) mvpoly_poly_eq_lem_1986) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 polynomial_rings_eq_lem_4406); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  obtain ⟨_, -, -, h₁'⟩ := tensor_liouville_eq_lem_382 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_42 hR hκ)) polynomial_rings_eq_lem_3516
  obtain ⟨C₅, core_arithmetic_le_lem_4402, h₅⟩ := matrix_linear_eq_lem_5724 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_42 hR hκ)) polynomial_rings_eq_lem_3516
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at core_arithmetic_le_lem_4402
  refine ⟨C₅ * (4 * g ^ 2 + 1), CoreArithmeticNs1418.core_arithmetic_le_lem_5758 (k := 9) hR (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 core_arithmetic_le_lem_4402) (by positivity) (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 9 hκ; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402 hcR hκ hR
  set Q := matrixMatrixDef_250 τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (val_fld_3972 (artinGaloisDef_1040 g) (artinGaloisDef_1040 g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have h_eq_hyp_4162 := (val_fld_3972 (artinGaloisDef_1040 g) (artinGaloisDef_1040 g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((val_fld_3972 (artinGaloisDef_1040 g) (artinGaloisDef_1040 g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ h_eq_hyp_4162).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := ((val_fld_5668 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, h_eq_hyp_1110, -, h_step_hyp_43142⟩ := val_fld_2330 g 𝔩 τ hN
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (h_eq_hyp_1110 N).1 hD
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast core_arithmetic_eq_lem_15176.1
  obtain ⟨he1, matrix_linear_eq_lem_6442, h_eq_hyp_1590, h_lt_hyp_2108⟩ := h_step_hyp_43142 N v core_arithmetic_eq_lem_15176
  set V : PlacedSiteTensor g ℝ := v.map (Int.cast : ℤ → ℝ)
  have h_exp_le_hyp_62 : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, matrix_eq_lem_448 V (V *ᵥ _), matrix_eq_lem_2306, matrix_linear_eq_lem_6442 _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine matrix_linear_eq_of_matrix_lem_758 _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      matrix_eq_lem_2184, matrix_eq_lem_2184, hW'.1.eq, matrix_linear_eq_lem_4534 τ hC,
      matrix_linear_eq_lem_4534 τ hC, matrix_eq_lem_448 V x, matrix_eq_lem_448 V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (artinGaloisDef_132 τ * matrix_linear_exists_lem_20 V (Matrix.of fun i j => y (i, j)) * artinGaloisDef_132 τ)).trace =
      (J (Fin g) ℝ * (matrix_linear_exists_lem_20 V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (artinGaloisDef_132 τ * (Matrix.of fun i j => y (i, j)) * artinGaloisDef_132 τ)).trace
    rw [← matrix_linear_eq_lem_11380 hN.2.1 (matrix_linear_exists_lem_20 V) N hnd he1 matrix_linear_eq_lem_6442 h_eq_hyp_1590, h_eq_hyp_1590,
      matrix_linear_eq_lem_11080 (matrix_linear_exists_lem_20 V) (artinGaloisDef_132 τ) hC (matrix_linear_eq_lem_7524 V) (matrix_linear_eq_lem_3224 V) h_lt_hyp_2108]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have matrix_linear_mem_lem_1702 : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, h_exp_le_hyp_62, smul_smul]
      congr 1
      field_simp
    have h1 := card_le_of_matrix_lem_10 _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ val_fld_4070] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, h_exp_le_hyp_62, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact matrix_linear_mem_lem_1702) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, core_arithmetic_eq_lem_15176.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem matrix_linear_eq_lem_13904 (val_fld_5668 : coefficientNorm) (val_fld_2330 : MatrixLinearNs992) : CoreArithmeticNs1418.IsAbelianHeightsLePred70 := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := matrix_linear_le_lem_2248 val_fld_5668 val_fld_2330 g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 b) (by positivity)), h.2⟩

end MatrixLinearNs2372


