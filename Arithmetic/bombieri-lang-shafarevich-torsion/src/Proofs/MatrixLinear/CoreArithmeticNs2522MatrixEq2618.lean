import Proofs.TensorLiouville.CoreArithmeticNs2522MatrixMatrix256
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart9
import Proofs.LinearRecurrence.CoreArithmeticNs2522SumProdLt
import Proofs.MatrixLinear.MatrixLinearNs2430MatrixLinearLePart2

namespace CoreArithmeticNs2522

open Matrix MatrixLinearNs2430 Polynomial

open private MatrixLinearNs2484.core_arithmetic_eq_of_matrix_lem_126 MatrixLinearNs2484.matrix_exists_lem_84 MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 from Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart9

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem MatrixLinearNs2484.matrix_eq_lem_2618 {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ} (p : MatrixLinearNs2484 P j)
    (p' : MatrixLinearNs2484 P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ matrixMatrixDef_256 j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.witt_subspace_prop_lem_2 (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← matrix_eq_lem_2224, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_240, ha, matrix_linear_eq_of_matrix_lem_240, ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem MatrixLinearNs54.sum_prop_of_matrix_lem_2 (hE : MatrixLinearNs54 j E) (h_exp_le_hyp_114 : MatrixLinearNs54 j' E') {r : ℕ} {a : Fin r → Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ matrixMatrixDef_256 j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.tensor_liouville_eq_lem_270 (ha i), Matrix.mul_assoc _ _ ((a i).map _),
      ← matrix_linear_eq_of_matrix_lem_536]
    rfl
  rw [e]
  have mvpoly_poly_eq_lem_416 (i) := h_exp_le_hyp_114.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ => mvpoly_poly_eq_lem_416 i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (mvpoly_poly_eq_lem_416 i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using h_exp_le_hyp_114.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem MatrixLinearNs54.sum_eq_of_matrix_lem_298 (hE : MatrixLinearNs54 j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r → Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.matrix_eq_fld]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc, mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

def computableDef_26 (t : ℕ) : ℕ := t * t * (matrixLinearDef_1620 (t * t) * t.factorial * matrixLinearDef_866 (t * t)) ^ 2 + t

theorem computable_eq_lem_726 : Computable computableDef_26 := by
  have := computable_eq_lem_864
  have : Computable matrixLinearDef_1620 := by
    unfold matrixLinearDef_1620
    fun_prop
  unfold computableDef_26
  fun_prop

theorem matrix_le_lem_88 : IsMatrixComputableExistsPred := by
  obtain ⟨H, hH, det_ne_zero_lem_178⟩ := matrix_computable_card_exists_lem
  have := computable_eq_lem_726
  refine ⟨fun t => H (computableDef_26 t) + t * t, by fun_prop, ?_⟩
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, h_step_hyp_48642, hQ, hM⟩ p' span ⟨h_step_hyp_61992, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := matrix_linear_exists_of_matrix_lem_58 h_step_hyp_61992
  obtain ⟨j'', p'', val_fld_4360⟩ := matrix_linear_exists_of_matrix_lem_58 hW
  obtain rfl : j' = j'' := p'.witt_subspace_prop_lem_2 (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [h_step_hyp_48642] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, abelianHeightsDef_64⟩ := MatrixLinearNs2484.matrix_exists_lem_84 p' p (T := N⁻¹ * Q) fun m => matrix_iff_lem_8.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_le_hyp_10052⟩ := MatrixLinearNs2484.matrix_exists_lem_84 p p' (T := M * (t.factorial • N)) fun m => matrix_iff_lem_8.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.artin_galois_exists_lem_144 val_fld_4360 (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 val_fld_4360 card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') abelianHeightsDef_64 h_le_hyp_10052 (MatrixLinearNs2484.core_arithmetic_eq_of_matrix_lem_126 p (by
      have c : (t.factorial • (1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)).map ((↑) : ℤ → ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc, Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, h_step_hyp_48642, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := det_ne_zero_lem_178 _ _ _ (computableDef_26 t) (card.trans le_add_self) pr.positive
    (pr.sum_prop_of_matrix_lem_2 val_fld_4360 ha free) (by
      rw [trace_sum, computableDef_26]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ matrixMatrixDef_220 j := matrix_iff_lem_114.1
    (sum_mem fun i _ => tensor_liouville_mem_of_matrix_lem_2 (pr.matrix_linear_mem_lem_506 val_fld_4360 (ha i)) (ha i))
  have pull := pr.sum_eq_of_matrix_lem_298 val_fld_4360.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (computableDef_26 t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x => p.matrix_eq_lem_2618 p' (a := Φ x) (nsmul_mem (tensor_liouville_mem_of_matrix_lem_2 (ha _)
    (matrix_iff_lem_114.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull, ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end CoreArithmeticNs2522
