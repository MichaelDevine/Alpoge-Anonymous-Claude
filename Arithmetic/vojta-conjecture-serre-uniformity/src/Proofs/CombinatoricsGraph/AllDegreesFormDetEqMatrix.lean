import Proofs.CoreArithmetic.AllDegreesFormAbsLeMatrix

namespace Arithmetic2.AllDegreesForm
open InnerProductSpace Matrix
open scoped InnerProductSpace

private lemma det_eq_of_matrix_lem_130 {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : IsMatrixEqZeroPred N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

theorem matrix_norm_abs_le_lem_4 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E)
    {G g : ℝ} (hg : 0 < g) (hG : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ G)
    (hg' : ∀ k, g ≤ ‖gramSchmidt ℝ b k‖) : ∃ U : Matrix (Fin d) (Fin d) ℤ, IsMatrixEqZeroPred U ∧
      (∀ i, ‖∑ j, (U i j : ℝ) • b j‖ ≤ d * (d : ℝ) ^ Nat.clog 2 d * G) ∧
      ∀ (c : Fin d → ℝ) i, |c i| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b j‖ / g := by
  classical
  have matrix_linear_eq_lem_5150 := gramSchmidt_def'' ℝ b
  have h_step_hyp_7524 : ∀ k l : Fin d, k ≠ l → ⟪gramSchmidt ℝ b k, gramSchmidt ℝ b l⟫_ℝ = 0 :=
    fun k l h => gramSchmidt_orthogonal ℝ b h
  obtain ⟨e, he⟩ : ∃ e, e = gramSchmidt ℝ b := ⟨_, rfl⟩
  simp only [← he] at matrix_linear_eq_lem_5150 h_step_hyp_7524 hG hg'
  have h_lt_hyp_36 : ∀ k, 0 < ‖e k‖ := fun k => hg.trans_le (hg' k)
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : Matrix (Fin d) (Fin d) ℝ, N = Matrix.of fun i k =>
      if k = i then 1 else if k < i then ⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hN : IsMatrixEqZeroPred N :=
    ⟨fun i => by simp [h_step_hyp_57466], fun i k hik => by simp [h_step_hyp_57466, hik.ne', not_lt.mpr hik.le]⟩
  have h_le_hyp_5800 : ∀ i, b i = ∑ k, N i k • e k := by
    intro i
    have hsplit : ∀ k, N i k • e k =
        (if k = i then e k else 0) + (if k < i then (⟪e k, b i⟫_ℝ / ‖e k‖ ^ 2) • e k else 0) := by
      intro k
      rcases lt_trichotomy k i with h | rfl | h
      · simp [h_step_hyp_57466, h, h.ne]
      · simp [h_step_hyp_57466]
      · simp [h_step_hyp_57466, h.ne', not_lt.mpr h.le]
    conv_lhs => rw [matrix_linear_eq_lem_5150 i]
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter]
    simp only [Finset.mem_univ, ite_true, RCLike.ofReal_real_eq_id, id]
    congr 2
    ext k
    simp
  obtain ⟨U, hU, h_step_hyp_39754⟩ := core_arithmetic_eq_lem_4652 d N hN
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, M = U.map (Int.cast : ℤ → ℝ) * N := ⟨_, rfl⟩
  rw [← h_step_hyp_22732] at h_step_hyp_39754
  have h_det_hyp_64 : IsUnit M.det := by
    rw [h_step_hyp_22732, det_mul, det_eq_of_matrix_lem_130 hN,
      det_eq_of_matrix_lem_130 (⟨fun i => by simp [hU.1 i], fun i j hij => by simp [hU.2 i j hij]⟩ :
        IsMatrixEqZeroPred (U.map (Int.cast : ℤ → ℝ)))]
    simp
  have artin_galois_le_lem_3434 : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ k, M i k • e k := by
    intro i
    simp only [h_le_hyp_5800, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, h_step_hyp_22732, Matrix.mul_apply]
    simp
  refine ⟨U, hU, fun i => ?_, fun c i => ?_⟩
  · rw [artin_galois_le_lem_3434 i]
    calc ‖∑ k, M i k • e k‖ ≤ ∑ k, ‖M i k • e k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (d : ℝ) ^ Nat.clog 2 d * G := by
        gcongr with k
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (h_step_hyp_39754 i k).1 (hG k) (norm_nonneg _) (by positivity)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * G := by simp [mul_assoc]
  · simp only [artin_galois_le_lem_3434]
    obtain ⟨x, h_step_hyp_6264⟩ : ∃ x, x = ∑ k, c k • ∑ l, M k l • e l := ⟨_, rfl⟩
    rw [← h_step_hyp_6264]
    obtain ⟨t, h_step_hyp_45322⟩ : ∃ t, t = c ᵥ* M := ⟨_, rfl⟩
    have hx : x = ∑ l, t l • e l := by
      rw [h_step_hyp_6264]
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, h_step_hyp_45322]
      simp [Matrix.vecMul, dotProduct]
    have ht : ∀ l, |t l| ≤ ‖x‖ / g := by
      intro l
      have hinner : ⟪e l, x⟫_ℝ = t l * ‖e l‖ ^ 2 := by
        rw [hx, inner_sum, Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        · intro m _ hml
          rw [real_inner_smul_right, h_step_hyp_7524 l m (Ne.symm hml), mul_zero]
        · simp
      have h1 := abs_real_inner_le_norm (e l) x
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖e l‖)] at h1
      have h2 : |t l| * ‖e l‖ ≤ ‖x‖ := by
        have h3 : |t l| * ‖e l‖ * ‖e l‖ ≤ ‖x‖ * ‖e l‖ := by nlinarith
        exact le_of_mul_le_mul_right h3 (h_lt_hyp_36 l)
      rw [le_div_iff₀ hg]
      exact (mul_le_mul_of_nonneg_left (hg' l) (abs_nonneg _)).trans h2
    have hc : c = t ᵥ* M⁻¹ := by
      rw [h_step_hyp_45322, vecMul_vecMul, mul_nonsing_inv _ h_det_hyp_64, vecMul_one]
    rw [show c i = (t ᵥ* M⁻¹) i from congrFun hc i]
    calc |(t ᵥ* M⁻¹) i| ≤ ∑ l, |t l * M⁻¹ l i| := by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, ‖x‖ / g * (d : ℝ) ^ Nat.clog 2 d := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (ht l) (h_step_hyp_39754 l i).2 (abs_nonneg _) (div_nonneg (norm_nonneg _) hg.le)
      _ = d * (d : ℝ) ^ Nat.clog 2 d * ‖x‖ / g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Arithmetic2.AllDegreesForm
