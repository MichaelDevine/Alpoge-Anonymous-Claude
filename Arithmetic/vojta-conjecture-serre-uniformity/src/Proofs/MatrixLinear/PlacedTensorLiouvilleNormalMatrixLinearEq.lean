module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart12

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem matrix_linear_eq_lem_12862 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem matrix_linear_eq_lem_3714 (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, matrix_linear_eq_lem_12862,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem matrix_linear_dvd_lem_68 (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, matrix_linear_eq_lem_3714, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def prodDef_114 (D : Data2 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem prod_mem_lem_290 (D : Data2 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    prodDef_114 D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem deg_lt_lem_14 (D : Data2 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (prodDef_114 D v₀ j f).degree < (e + j * (k - 2) : ℕ) := deg_nat_deg_abs_le_lem fun coeff_ne_zero_of_val_lem => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, matrixMatrixDef_274 (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => matrix_nat_deg_le_lem_2 _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem matrix_linear_le_lem_2102 (j e : ℕ) :
    (D.polynomialRingsDef_1168 e).map (matrixCoeffDef_4 (prodDef_114 D v₀ j) e (e + j * (k - 2))) ≤ D.polynomialRingsDef_1168 (e + j * (k - 2)) := by
  rw [core_arithmetic_eq_lem_13742, core_arithmetic_eq_lem_13742]
  refine le_iInf fun v => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (iInf_le _ v)).trans (matrix_linear_le_of_matrix_det_lem_34 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | core_arithmetic_eq_lem_15176
  · refine ⟨prodDef_114 D v j (matrixMatrixDef_274 (D.g v) 1 ^ (e - 1 - i)),
      (deg_lt_lem_14 D hk v j (deg_lt_of_matrix_lem_2 _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem, matrixMatrixDef_274, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.IsMatrixLePred24 core_arithmetic_eq_lem_15176 (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : matrixMatrixDef_274 (D.g v) 0 ^ i ∣ prodDef_114 D v₀ j (matrix_linear_eq_of_mvpoly_poly_lem (D.g v) e i) :=
      (matrix_linear_dvd_lem_68 _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, deg_nat_deg_abs_le_lem fun coeff_ne_zero_of_val_lem => ?_, hf⟩
    have deg : (matrixMatrixDef_274 (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : matrixMatrixDef_274 (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl coeff_ne_zero_of_val_lem)).2 (deg_lt_lem_14 D hk v₀ j (matrix_det_deg_exists_lem (D.g v) hi))
    rw [hf, natDegree_mul hl coeff_ne_zero_of_val_lem, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem matrix_linear_eq_lem_7040 (hoff : D.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    D.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => (D.polynomialRingsDef_1168 (e + j * (k - 2))).map (matrixDef_770 (0, 1) _) := by
  intro x hx
  refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, matrix_linear_le_lem_2102 D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), matrix_sum_iff_lem_12,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [matrixCoeffDef_4, prod_mem_lem_290, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [matrixDef_770, eval_prod, matrixMatrixDef_274]
  · simp [matrixCoeffDef_4, prod_mem_lem_290, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [matrixDef_770, this]
end Normal

theorem matrix_linear_le_of_matrix_det_lem_38 (D : Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => A j) :
    D.matrix_linear_le_lem_1634 e e' ≤ complex_analytic_mem_lem g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (h.trans_eq (matrix_lt_lem_100 A e).symm)).trans ?_
  refine matrix_linear_le_of_matrix_det_lem_34 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (matrix_deg_nat_deg_le_lem ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, matrix_linear_eq_of_mvpoly_poly_lem, matrixMatrixDef_274, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem matrix_linear_eq_of_matrix_det_lem_148 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (complex_analytic_mem_lem g A e).map (matrixMatrixDef_86 g q e) ≤ sum_eq_of_has_deriv_lem fun j : Fin q => A j := by
  have : matrixMatrixDef_86 g q e * matrixDef_736 g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (det_ne_zero_of_matrix_lem_50 hg e).isUnit
  rw [complex_analytic_mem_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_46, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (matrix_linear_iff_lem_502 _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem matrix_linear_ne_zero_lem_478 (D : Data2 M k) {β : ℝ} (h : D.IsArtinGaloisLtPred2 β ≠ 0) (n : ℕ) : D.IsArtinGaloisLtPred2 (β - n) = D.IsArtinGaloisLtPred2 β + n := by
  simp only [Data2.IsArtinGaloisLtPred2, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem matrix_linear_eq_of_matrix_det_lem_102 (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.MatrixLinearNs2764 (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤
      sum_eq_of_has_deriv_lem fun j : Fin q => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have h_step_hyp_20590 : D.MatrixLinearNs2764 (matrixMatrixDef_62 g) :=
    ⟨by simp [matrixMatrixDef_62, hc], fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_62, h₁, hc] using hoff.2 v⟩
  refine (D.matrix_linear_eq_of_matrix_det_lem_86 hg h_step_hyp_20590 (D.IsArtinGaloisLtPred2 β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.IsArtinGaloisLtPred2 β) 0 with h | h
  · rw [h, CoreArithmeticNs170.Sub.matrix_iff_lem_18]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 β + j * (k - 2))).map (matrixDef_770 (0, 1) _) := fun i j h =>
    D.mono_sum_eq_lem_2 hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_of_matrix_det_lem_38 D hg h₁ mono (Nat.le_add_right _ q) (matrix_linear_eq_lem_7040 D hk h₀ hoff _))).trans
    ((matrix_linear_eq_of_matrix_det_lem_148 hg _ (Nat.le_add_left q _)).trans (convex_measure_le_lem_480 fun j => ?_))
  rw [Data2.convex_measure_eq_lem_4358, D.matrix_le_lem_62 _ hoff, ← matrix_linear_ne_zero_lem_478 D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem matrix_linear_eq_of_matrix_det_lem_156 (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) (β : ℝ) (q : ℕ) : (D.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 g q ≤
      sum_eq_of_has_deriv_lem fun j : Fin q => (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_62]
    linear_combination h)
  have IsMatrixLePred24 : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.IsMatrixLePred24 h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data2 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, IsMatrixLePred24,
    D.z, D.R, D.int⟩
  have fib : E.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
    rw [convex_measure_eq_of_matrix_det_lem_16 D E γ hγ (fun _ => rfl) rfl]
    simp [γ, matrixMatrixDef_62]
  have mvpoly_poly_ideal_eq_zero_lem_10 : (E.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 (g * γ) q = (D.matrixLinearDef_38.step β).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
    rw [convex_measure_eq_lem_6746 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact MatrixLinearNs1896.convex_measure_eq_of_matrix_lem_134 _ _ g q
  rw [← fib, ← mvpoly_poly_ideal_eq_zero_lem_10]
  refine matrix_linear_eq_of_matrix_det_lem_102 E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, matrixMatrixDef_62] using hoff.2 v
  · simp [row, γ, mul_comm]

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
