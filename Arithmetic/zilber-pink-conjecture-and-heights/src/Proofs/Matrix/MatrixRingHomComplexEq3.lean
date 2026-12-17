import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplexEq35

noncomputable section
namespace aux_sym_9078.MatrixRingHomNs3
open Matrix Complex aux_sym_9078.MatrixDetNs53
open scoped ComplexOrder
variable {g : ℕ}

theorem eq_of_matrix_lem_157 (A B : Matrix (Fin g) (Fin g) ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem aux_eq_lem_8568 (A : AuxNs196 g ℝ) : toC (-A) = -toC A := by
  ext i j
  simp [toC]

theorem aux_eq_lem_8121 (τ : aux_sym_3628 g) : (aux_sym_9036 (aux_sym_2528 τ))ᴴ = (aux_sym_9036 τ)ᵀ := by
  have h := complex_eq_lem_759 (aux_sym_2528 τ)
  rw [aux_eq_lem_9094] at h
  rw [Matrix.conjTranspose, Matrix.transpose_map, ← h]
  rfl

theorem complex_eq_lem_495 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) : J (Fin g) ℂ * aux_sym_1179 τ = -(aux_sym_9036 τ)ᵀ := by
  simp [Matrix.J, aux_sym_1179, aux_sym_9036, Matrix.fromBlocks_mul_fromRows, Matrix.transpose_fromCols, hτ.eq]

theorem eq_of_complex_lem_394 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {X X' : AuxNs196 g ℂ}
    (h₁ : X * aux_sym_1179 τ = X' * aux_sym_1179 τ) (h₂ : X * aux_sym_1179 (aux_sym_2528 τ) = X' * aux_sym_1179 (aux_sym_2528 τ)) : X = X' := by
  have hs := split h
  have key : ∀ Z : AuxNs196 g ℂ, (2 * I) • Z = Z * aux_sym_1179 τ * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 (aux_sym_2528 τ) -
      Z * aux_sym_1179 (aux_sym_2528 τ) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 τ := by
    intro Z
    have := congrArg (Z * ·) hs
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this.symm
  have h_step_17376 : (2 * I : ℂ) ≠ 0 := by simp
  apply smul_right_injective _ h_step_17376
  simp only [key, h₁, h₂]


theorem complex_lem_54 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) :
    toC (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) * aux_sym_1179 τ₀ =
      (I • (aux_sym_9036 τ₀)ᵀ) * (1 - s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) * s *
        ((2 * I) • (τ₀.map im).map ofReal)) := by
  have hY : toC (auxDef_3694 τ₀ s) = aux_sym_1179 (aux_sym_2528 τ₀) * s * aux_sym_9036 (aux_sym_2528 τ₀) +
      aux_sym_1179 τ₀ * s.map (starRingEnd ℂ) * aux_sym_9036 τ₀ := by
    rw [complex_eq_lem_374, complex_eq_lem_45]
    rfl
  have h_step_42372 : toC (auxDef_3694 τ₀ s) * aux_sym_1179 τ₀ =
      aux_sym_1179 (aux_sym_2528 τ₀) * s * ((2 * I) • (τ₀.map im).map ofReal) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (aux_sym_1179 τ₀ * _), aux_eq_zero_lem_913, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc (aux_sym_1179 (aux_sym_2528 τ₀) * s), aux_eq_lem_6691]
  have h_step_16686 : toC (auxDef_3694 τ₀ s) * aux_sym_1179 (aux_sym_2528 τ₀) =
      aux_sym_1179 τ₀ * s.map (starRingEnd ℂ) * (-((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [hY, Matrix.add_mul, Matrix.mul_assoc (aux_sym_1179 (aux_sym_2528 τ₀) * s), aux_eq_zero_lem_913, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc (aux_sym_1179 τ₀ * _), aux_eq_lem_10109]
  have h_step_16517 : toC (auxDef_3694 τ₀ s) * toC (auxDef_3694 τ₀ s) * aux_sym_1179 τ₀ = aux_sym_1179 τ₀ * (s.map (starRingEnd ℂ) *
      (-((2 * I) • (τ₀.map im).map ofReal)) * s * ((2 * I) • (τ₀.map im).map ofReal)) := by
    rw [Matrix.mul_assoc, h_step_42372, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_step_16686]
    simp only [Matrix.mul_assoc]
  have hq : toC (aux_sym_9137 τ₀) = -(J (Fin g) ℂ * toC (aux_sym_822 τ₀)) := by
    rw [aux_sym_9137, aux_eq_lem_8568, aux_sym_1751, complex_eq_lem_141]
  rw [aux_sym_1751, aux_sym_10480, aux_eq_lem_3985, aux_sym_1751, hq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h_step_16517,
    ← Matrix.mul_one (aux_sym_1179 τ₀), Matrix.mul_assoc (aux_sym_1179 τ₀) 1, Matrix.one_mul, ← Matrix.mul_sub,
    ← Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, aux_eq_lem_7686 h, Matrix.mul_smul, complex_eq_lem_495 h.1]
  simp

theorem complex_lem_90 (τ₀ D : aux_sym_3628 g) :
    ((2 : ℂ) • ((aux_sym_9036 (aux_sym_2528 τ₀))ᴴ * D * aux_sym_9036 (aux_sym_2528 τ₀) + ((aux_sym_9036 (aux_sym_2528 τ₀))ᴴ * D * aux_sym_9036 (aux_sym_2528 τ₀))ᵀ)) * aux_sym_1179 τ₀ =
      (2 : ℂ) • ((aux_sym_9036 τ₀)ᵀ * D * ((2 * I) • (τ₀.map im).map ofReal)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, aux_eq_lem_8121, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc _ (aux_sym_9036 (aux_sym_2528 τ₀)), aux_eq_lem_6691,
    Matrix.mul_assoc ((aux_sym_9036 (aux_sym_2528 τ₀))ᵀ), Matrix.mul_assoc Dᵀ, aux_eq_zero_lem_913, Matrix.mul_zero, Matrix.mul_zero,
    add_zero]

theorem complex_lem_241 (W y t s : aux_sym_3628 g) (hW : W * y = 1) :
    I • (1 - t * -((2 * I) • y) * s * ((2 * I) • y)) =
      (2 : ℂ) • (((1 / 4 : ℂ) • W - t * y * s) * ((2 * I) • y)) := by
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg, smul_smul, Matrix.mul_assoc, hW, smul_sub, sub_neg_eq_add, smul_add]
  have e1 : I * (2 * I * (2 * I)) = -(2 * (2 * I)) := by
    ring_nf
    rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]
    ring
  have e2 : (2 : ℂ) * (2 * I * (1 / 4)) = I := by ring
  rw [e1, e2, neg_smul, ← sub_eq_add_neg]

theorem aux_lem_17171 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) {s : aux_sym_3628 g} (hs : s ∈ aux_sym_8326 τ₀) :
    (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)).PosDef := by
  obtain ⟨hsym, hD⟩ := hs
  set D : aux_sym_3628 g := (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s
    with h_step_7547
  set H : AuxNs196 g ℂ := (aux_sym_9036 (aux_sym_2528 τ₀))ᴴ * D * aux_sym_9036 (aux_sym_2528 τ₀) with hH
  have h_step_14552 : ((τ₀.map im)⁻¹).map ofReal * (τ₀.map im).map ofReal = 1 := by
    rw [← eq_of_matrix_lem_157, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit),
      Matrix.map_one _ ofReal_zero ofReal_one]
  have h_step_53213 : sᴴ = s.map (starRingEnd ℂ) := by
    rw [Matrix.conjTranspose, hsym.eq]
    rfl
  have h_step_17170 : toC (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) * aux_sym_1179 τ₀ = ((2 : ℂ) • (H + Hᵀ)) * aux_sym_1179 τ₀ := by
    rw [complex_lem_54 h, hH, complex_lem_90, h_step_7547, h_step_53213, Matrix.smul_mul, Matrix.mul_assoc (aux_sym_9036 τ₀)ᵀ,
      ← Matrix.mul_smul, ← Matrix.mul_smul, complex_lem_241 _ _ _ _ h_step_14552]
  have h_step_3241 : D.map (starRingEnd ℂ) = Dᵀ := by
    conv_rhs => rw [← (hD.1 : Dᴴ = D)]
    ext i j
    simp [Matrix.conjTranspose_apply]
  have h_step_3871 : H.map (starRingEnd ℂ) = Hᵀ := by
    have hL : ((aux_sym_9036 (aux_sym_2528 τ₀))ᴴ).map (starRingEnd ℂ) = (aux_sym_9036 (aux_sym_2528 τ₀))ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hL' := complex_eq_lem_759 (aux_sym_2528 τ₀)
    rw [aux_eq_lem_9094] at hL'
    rw [hH, Matrix.map_mul, Matrix.map_mul, hL, h_step_3241, hL', Matrix.transpose_mul, Matrix.transpose_mul,
      aux_eq_lem_8121, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hFc : ((2 : ℂ) • (H + Hᵀ)).map (starRingEnd ℂ) = (2 : ℂ) • (H + Hᵀ) := by
    have h_step_48107 : Hᵀ.map (starRingEnd ℂ) = H := by
      rw [Matrix.transpose_map, h_step_3871, Matrix.transpose_transpose]
    ext i j
    have a := congrFun (congrFun h_step_3871 i) j
    have b := congrFun (congrFun h_step_48107 i) j
    simp only [Matrix.map_apply] at a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
      map_ofNat, a, b]
    ring
  have hR : toC (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) * aux_sym_1179 (aux_sym_2528 τ₀) =
      ((2 : ℂ) • (H + Hᵀ)) * aux_sym_1179 (aux_sym_2528 τ₀) := by
    have := congrArg (fun X => X.map (starRingEnd ℂ)) h_step_17170
    simp only [Matrix.map_mul] at this
    rwa [complex_eq_lem_231, complex_eq_lem_340, hFc] at this
  have hE := eq_of_complex_lem_394 h h_step_17170 hR
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    apply complex_injective_lem_3
    rw [aux_eq_lem_12793, hE, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  · intro x hx
    set aux_sym_10735 : aux_sym_6975 g → ℂ := fun i => (x i : ℂ) with hxc
    have h_step_14244 : star aux_sym_10735 = aux_sym_10735 := by
      funext i
      simp [aux_sym_10735]
    have e1 : ((star x ⬝ᵥ (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) *ᵥ x : ℝ) : ℂ) =
        aux_sym_10735 ⬝ᵥ (toC (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) *ᵥ aux_sym_10735) := by
      simp [aux_sym_10735, toC, dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    have aux_sym_7858 : aux_sym_10735 ⬝ᵥ (H *ᵥ aux_sym_10735) = star (aux_sym_9036 (aux_sym_2528 τ₀) *ᵥ aux_sym_10735) ⬝ᵥ (D *ᵥ (aux_sym_9036 (aux_sym_2528 τ₀) *ᵥ aux_sym_10735)) := by
      rw [hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, h_step_14244]
    have e2 : aux_sym_10735 ⬝ᵥ (((2 : ℂ) • (H + Hᵀ)) *ᵥ aux_sym_10735) =
        4 * (star (aux_sym_9036 (aux_sym_2528 τ₀) *ᵥ aux_sym_10735) ⬝ᵥ (D *ᵥ (aux_sym_9036 (aux_sym_2528 τ₀) *ᵥ aux_sym_10735))) := by
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.dotProduct_mulVec aux_sym_10735 Hᵀ, Matrix.vecMul_transpose, dotProduct_comm (H *ᵥ aux_sym_10735), aux_sym_7858,
        smul_eq_mul]
      ring
    have hu : aux_sym_9036 (aux_sym_2528 τ₀) *ᵥ aux_sym_10735 ≠ 0 := by
      intro hu0
      have hconj : aux_sym_9036 τ₀ *ᵥ aux_sym_10735 = 0 := by
        funext i
        have := RingHom.map_mulVec (starRingEnd ℂ) (aux_sym_9036 (aux_sym_2528 τ₀)) aux_sym_10735 i
        have hL' := complex_eq_lem_759 (aux_sym_2528 τ₀)
        rw [aux_eq_lem_9094] at hL'
        rw [hu0, hL'] at this
        have hx' : ⇑(starRingEnd ℂ) ∘ aux_sym_10735 = aux_sym_10735 := h_step_14244
        rw [hx'] at this
        simpa using this.symm
      have aux_sym_2720 := split h
      have h0 : ((2 * I) • (1 : AuxNs196 g ℂ)) *ᵥ aux_sym_10735 = 0 := by
        rw [← aux_sym_2720, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu0, ← Matrix.mulVec_mulVec aux_sym_10735 _ (aux_sym_9036 τ₀),
          hconj]
        simp
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      have h_step_48182 : aux_sym_10735 = 0 := (smul_eq_zero.mp h0).resolve_left (by simp)
      apply hx
      funext i
      have := congrFun h_step_48182 i
      simpa [aux_sym_10735] using this
    have hpos := hD.dotProduct_mulVec_pos hu
    have h4 : (0 : ℂ) < ((star x ⬝ᵥ (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)) *ᵥ x : ℝ) : ℂ) := by
      rw [e1, hE, e2]
      exact mul_pos (by norm_num) hpos
    exact_mod_cast h4

end aux_sym_9078.MatrixRingHomNs3
