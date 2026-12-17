import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetComplexEq35

noncomputable section
namespace aux_sym_9078.MatrixDetNs40
open Matrix Complex aux_sym_9078.MatrixDetNs53
variable {g : ℕ}

theorem complex_eq_lem_96 {σ : aux_sym_3628 g} (hσ : σ.IsSymm) : (aux_sym_1179 σ)ᵀ = -(aux_sym_9036 σ * J (Fin g) ℂ) := by
  ext i j
  rcases j with j | j <;>
    simp [aux_sym_1179, aux_sym_9036, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem complex_eq_lem_322 {σ : aux_sym_3628 g} (hσ : σ.IsSymm) : (aux_sym_9036 σ)ᵀ = -(J (Fin g) ℂ * aux_sym_1179 σ) := by
  ext i j
  rcases i with i | i <;>
    simp [aux_sym_1179, aux_sym_9036, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hσ.apply]
  all_goals simp only [eq_comm]

theorem complex_eq_zero_lem_41 {σ t : aux_sym_3628 g} (hσ : σ.IsSymm) (ht : t.IsSymm) :
    (aux_sym_1179 σ * t * aux_sym_9036 σ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * (aux_sym_1179 σ * t * aux_sym_9036 σ) = 0 := by
  rw [transpose_mul, transpose_mul, complex_eq_lem_96 hσ, complex_eq_lem_322 hσ, ht.eq]
  simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_neg, J_squared, Matrix.mul_one]
  abel

theorem complex_eq_lem_603 {m n : Type} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem aux_lem_17085 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) {s : aux_sym_3628 g} (hs : s.IsSymm) : aux_sym_2941 (auxDef_3694 τ₀ s) := by
  have hτ : τ₀.IsSymm := h.1
  have hb : (aux_sym_2528 τ₀).IsSymm := hτ.map _
  have hs' : (s.map (starRingEnd ℂ)).IsSymm := hs.map _
  show (auxDef_3694 τ₀ s)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * auxDef_3694 τ₀ s = 0
  apply complex_injective_lem_3
  have e1 := complex_eq_zero_lem_41 hb hs
  have e2 := complex_eq_zero_lem_41 hτ hs'
  rw [← complex_eq_lem_45] at e2
  have hz : toC (0 : AuxNs196 g ℝ) = 0 := by ext i j; simp [toC]
  rw [aux_eq_lem_1686, aux_sym_1751, aux_sym_1751, aux_eq_lem_12793, complex_eq_lem_141, complex_eq_lem_374, hz, transpose_add,
    Matrix.add_mul, Matrix.mul_add]
  have h_step_44587 : (aux_sym_6817 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * aux_sym_6817 τ₀ s = 0 := e1
  calc _ = ((aux_sym_6817 τ₀ s)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * aux_sym_6817 τ₀ s) +
        (((aux_sym_6817 τ₀ s).map (starRingEnd ℂ))ᵀ * J (Fin g) ℂ +
          J (Fin g) ℂ * (aux_sym_6817 τ₀ s).map (starRingEnd ℂ)) := by abel
    _ = 0 := by rw [h_step_44587, e2, add_zero]

theorem aux_mem_lem_388 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : auxDef_3694 τ₀ s ∈ aux_sym_19 τ₀ := by
  rw [aux_sym_19, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  apply complex_injective_lem_3
  have hz : toC (0 : AuxNs196 g ℝ) = 0 := by ext i j; simp [toC]
  have c1 := aux_eq_lem_14298 h s
  have c2 := aux_eq_lem_10331 h s
  have aux_sym_10146 : toC (aux_sym_822 τ₀) * (aux_sym_6817 τ₀ s).map (starRingEnd ℂ) = I • (aux_sym_6817 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c1
    simp only [Matrix.map_mul, complex_eq_lem_231, complex_eq_lem_603] at this
    simpa using this
  have aux_sym_10046 : (aux_sym_6817 τ₀ s).map (starRingEnd ℂ) * toC (aux_sym_822 τ₀) = (-I) • (aux_sym_6817 τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M => M.map (starRingEnd ℂ)) c2
    simp only [Matrix.map_mul, complex_eq_lem_231, complex_eq_lem_603] at this
    simpa using this
  rw [aux_eq_lem_1686, aux_sym_1751, aux_sym_1751, complex_eq_lem_374, hz, Matrix.mul_add, Matrix.add_mul, c1, c2, aux_sym_10146, aux_sym_10046]
  simp only [neg_smul]
  abel

theorem aux_lem_8691 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_19 τ₀) :
    aux_sym_9036 (aux_sym_2528 τ₀) * toC Y * aux_sym_1179 τ₀ = 0 := by
  rw [aux_sym_19, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply] at hY
  have hc : toC (aux_sym_822 τ₀) * toC Y = -(toC Y * toC (aux_sym_822 τ₀)) := by
    rw [← aux_sym_1751, ← aux_sym_1751, eq_neg_iff_add_eq_zero, ← aux_eq_lem_1686, hY]
    ext i j; simp [toC]
  have e1 : aux_sym_9036 (aux_sym_2528 τ₀) * (toC (aux_sym_822 τ₀) * toC Y) * aux_sym_1179 τ₀ = I • (aux_sym_9036 (aux_sym_2528 τ₀) * toC Y * aux_sym_1179 τ₀) := by
    rw [← Matrix.mul_assoc, aux_eq_lem_3436 h]
    simp only [Matrix.smul_mul]
  have e2 : aux_sym_9036 (aux_sym_2528 τ₀) * (toC (aux_sym_822 τ₀) * toC Y) * aux_sym_1179 τ₀ =
      -(I • (aux_sym_9036 (aux_sym_2528 τ₀) * toC Y * aux_sym_1179 τ₀)) := by
    rw [hc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_7686 h]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have aux_sym_7858 : (2 * I) • (aux_sym_9036 (aux_sym_2528 τ₀) * toC Y * aux_sym_1179 τ₀) = 0 := by
    rw [two_mul, add_smul]
    rw [e1] at e2
    rw [eq_neg_iff_add_eq_zero] at e2
    exact e2
  exact (smul_eq_zero.mp aux_sym_7858).resolve_left (by simp [Complex.I_ne_zero])

theorem aux_eq_lem_16148 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_19 τ₀)
    (hS : aux_sym_2941 Y) : ∃! s : aux_sym_3628 g, s.IsSymm ∧ auxDef_3694 τ₀ s = Y := by
  have hτ : τ₀.IsSymm := h.1
  set y : Matrix (Fin g) (Fin g) ℝ := τ₀.map im with hy
  have aux_sym_6395 : IsUnit y.det := (h.2.det_pos).ne'.isUnit
  have h_step_24281 : y.IsSymm := hτ.map _
  set y' : aux_sym_3628 g := y.map ofReal with hy'
  set W : aux_sym_3628 g := (y⁻¹).map ofReal with hW
  have key : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  have h_step_22255 : W * y' = 1 := by
    rw [hW, hy', ← key, Matrix.nonsing_inv_mul _ aux_sym_6395, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_step_4077 : y' * W = 1 := by
    rw [hW, hy', ← key, Matrix.mul_nonsing_inv _ aux_sym_6395, Matrix.map_one _ ofReal_zero ofReal_one]
  have hsplit : aux_sym_1179 τ₀ * W * aux_sym_9036 (aux_sym_2528 τ₀) - aux_sym_1179 (aux_sym_2528 τ₀) * W * aux_sym_9036 τ₀ = (2 * I) • 1 := split h
  have h_step_18726 : aux_sym_9036 (aux_sym_2528 τ₀) * (toC Y * aux_sym_1179 τ₀) = 0 := by
    rw [← Matrix.mul_assoc]; exact aux_lem_8691 h hY
  have h_step_16686 : aux_sym_1179 (aux_sym_2528 τ₀) * (W * (aux_sym_9036 τ₀ * (toC Y * aux_sym_1179 τ₀))) = -((2 * I) • (toC Y * aux_sym_1179 τ₀)) := by
    have := congrArg (· * (toC Y * aux_sym_1179 τ₀)) hsplit
    simp only [Matrix.sub_mul, Matrix.mul_assoc, h_step_18726, Matrix.mul_zero, zero_sub, Matrix.smul_mul,
      Matrix.one_mul] at this
    rw [← this, neg_neg]
  have h_step_27748 : (toC Y)ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * toC Y) := by
    have := congrArg toC hS
    rw [aux_eq_lem_1686, aux_sym_1751, aux_sym_1751, aux_eq_lem_12793, complex_eq_lem_141] at this
    rw [eq_neg_iff_add_eq_zero, this]
    ext i j; simp [toC]
  have h_step_54597 : Wᵀ = W := by
    rw [hW, ← Matrix.transpose_map, Matrix.transpose_nonsing_inv, h_step_24281.eq]
  have h_step_26114 : (aux_sym_9036 τ₀ * toC Y * aux_sym_1179 τ₀)ᵀ = aux_sym_9036 τ₀ * toC Y * aux_sym_1179 τ₀ := by
    rw [transpose_mul, transpose_mul, complex_eq_lem_96 hτ, complex_eq_lem_322 hτ]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have h_step_16957 : ∀ X : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ, J (Fin g) ℂ * (J (Fin g) ℂ * X) = -X := by
      intro X; rw [← Matrix.mul_assoc, J_squared, Matrix.neg_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc (toC Y)ᵀ, h_step_27748, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc (J (Fin g) ℂ) (toC Y), h_step_16957, neg_neg]
  refine ⟨(1 / 4 : ℂ) • (W * (aux_sym_9036 τ₀ * toC Y * aux_sym_1179 τ₀) * W), ⟨?_, ?_⟩, ?_⟩
  · show (_)ᵀ = _
    rw [transpose_smul, transpose_mul, transpose_mul, h_step_54597, h_step_26114]
    simp only [Matrix.mul_assoc]
  · apply aux_eq_lem_6828 h
    rw [complex_eq_lem_374, complex_eq_lem_45, Matrix.add_mul]
    simp only [aux_sym_6817, Matrix.mul_assoc, aux_eq_zero_lem_913, Matrix.mul_zero, add_zero]
    have h_step_36402 : aux_sym_9036 (aux_sym_2528 τ₀) * aux_sym_1179 τ₀ = (2 * I) • y' := aux_eq_lem_6691 τ₀
    rw [h_step_36402]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, h_step_22255, Matrix.mul_one, h_step_16686,
      smul_neg]
    rw [← neg_smul]
    have hc : -(2 * I * (1 / 4) * (2 * I)) = 1 := by
      ring_nf; rw [I_sq]; norm_num
    rw [hc, one_smul]
  · rintro s' ⟨-, hs'⟩
    have h_step_12413 : aux_sym_9036 τ₀ * toC (auxDef_3694 τ₀ s') * aux_sym_1179 τ₀ = (4 : ℂ) • (y' * s' * y') := aux_lem_20450 τ₀ s'
    rw [hs'] at h_step_12413
    rw [h_step_12413, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show W * (y' * s' * y') * W = W * y' * s' * (y' * W) by simp only [Matrix.mul_assoc], h_step_22255, h_step_4077,
      Matrix.one_mul, Matrix.mul_one]
    norm_num

end aux_sym_9078.MatrixDetNs40
