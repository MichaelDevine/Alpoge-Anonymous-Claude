module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix94
public import Proofs.MatrixLinear.PolynomialRingsNs260DetLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem matrix_linear_le_of_cont_lem_2 {n : Type*} [Fintype n] (f : (n → ℝ) → ℝ) (hf : Continuous f)
    (supp_deg_mem_lem : ∀ (t : ℝ) (x : n → ℝ), f (t • x) = t ^ 2 * f x) (hpos : ∀ x, x ≠ 0 → 0 < f x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x, μ * (x ⬝ᵥ x) ≤ f x := by
  have core_arithmetic_eq_zero_lem_46 : f 0 = 0 := by simpa using supp_deg_mem_lem 0 0
  have hnn : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ x := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  set S : Set (n → ℝ) := {x | x ⬝ᵥ x = 1}
  have hSc : IsCompact S := by
    refine (isCompact_closedBall (0 : n → ℝ) 1).of_isClosed_subset
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hx1 : x ⬝ᵥ x = 1 := hx
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    linarith
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ x : n → ℝ, x ≠ 0 →
      (Real.sqrt (x ⬝ᵥ x))⁻¹ • x ∈ S ∧ f x = x ⬝ᵥ x * f ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) := by
    intro x hx
    have h_lt_hyp_1972 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (hnn x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hs : Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (hnn x)
    have hs0 : Real.sqrt (x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.mpr h_lt_hyp_1972).ne'
    constructor
    · show ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hnn x), inv_mul_cancel₀ h_lt_hyp_1972.ne']
    · rw [supp_deg_mem_lem, inv_pow, hs, ← mul_assoc, mul_inv_cancel₀ h_lt_hyp_1972.ne', one_mul]
  by_cases coeff_ne_zero_of_val_lem : S.Nonempty
  · obtain ⟨x₀, hx₀, artin_galois_exists_of_submodule_matrix_lem⟩ := hSc.exists_isMinOn coeff_ne_zero_of_val_lem hf.continuousOn
    have h_ne_zero_hyp_1012 : x₀ ≠ 0 := by
      rintro rfl
      have h : (0 : n → ℝ) ⬝ᵥ 0 = 1 := hx₀
      simp at h
    refine ⟨f x₀, hpos x₀ h_ne_zero_hyp_1012, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, core_arithmetic_eq_zero_lem_46]
    · obtain ⟨hmem, heq⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 x hx
      rw [heq, mul_comm]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp artin_galois_exists_of_submodule_matrix_lem _ hmem) (hnn x)
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, core_arithmetic_eq_zero_lem_46]
    · exact absurd ⟨_, (nat_deg_eq_of_mvpoly_poly_lem_12 x hx).1⟩ coeff_ne_zero_of_val_lem

theorem matrix_linear_eq_of_matrix_lem_518 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₁₁.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ))ᵀ
      - γ.toBlocks₁₂.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ))ᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  rw [← fromBlocks_toBlocks γ] at h
  have h21 := congrArg toBlocks₂₁ h
  simp [J, fromBlocks_transpose, fromBlocks_multiply] at h21
  have h' : γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1 := by
    have h_eq_hyp_3168 := congrArg transpose h21
    simpa [transpose_add, transpose_mul, transpose_neg, sub_eq_add_neg] using h_eq_hyp_3168
  have h2 := congrArg (Int.castRingHom ℝ).mapMatrix h'
  rw [map_sub, map_mul, map_mul, map_one] at h2
  simpa [RingHom.mapMatrix_apply, transpose_map] using h2


def IsMatrixMatrixExistsPred26 (X Y : Matrix (Fin g) (Fin g) ℝ) (q d : Fin g → ℝ) : ℝ :=
  (Xᵀ *ᵥ q + d) ⬝ᵥ (Y⁻¹ *ᵥ (Xᵀ *ᵥ q + d)) + q ⬝ᵥ (Y *ᵥ q)

theorem matrix_linear_le_of_matrix_lem_24 (X : Matrix (Fin g) (Fin g) ℝ) {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ μ : ℝ, 0 < μ ∧ ∀ q d, μ * (q ⬝ᵥ q + d ⬝ᵥ d) ≤ IsMatrixMatrixExistsPred26 X Y q d := by
  have hq : Continuous fun w : Fin g ⊕ Fin g → ℝ => fun i => w (Sum.inl i) :=
    continuous_pi fun i => continuous_apply _
  have hd : Continuous fun w : Fin g ⊕ Fin g → ℝ => fun i => w (Sum.inr i) :=
    continuous_pi fun i => continuous_apply _
  have hp : Continuous fun w : Fin g ⊕ Fin g → ℝ => Xᵀ *ᵥ (fun i => w (Sum.inl i)) + fun i => w (Sum.inr i) :=
    (continuous_const.matrix_mulVec hq).add hd
  obtain ⟨μ, hμ, h⟩ := matrix_linear_le_of_cont_lem_2
    (fun w : Fin g ⊕ Fin g → ℝ => IsMatrixMatrixExistsPred26 X Y (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)))
    (hp.dotProduct (continuous_const.matrix_mulVec hp) |>.add
      (hq.dotProduct (continuous_const.matrix_mulVec hq)))
    (fun t w => by
      have e1 : (fun i => (t • w) (Sum.inl i)) = t • fun i => w (Sum.inl i) := rfl
      have e2 : (fun i => (t • w) (Sum.inr i)) = t • fun i => w (Sum.inr i) := rfl
      simp only [IsMatrixMatrixExistsPred26, e1, e2, mulVec_smul, ← smul_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)
    (fun w hw => by
      have polynomial_rings_eq_lem_1442 := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => w (Sum.inl i))
      have hp0 := hY.inv.posSemidef.dotProduct_mulVec_nonneg
        (Xᵀ *ᵥ (fun i => w (Sum.inl i)) + fun i => w (Sum.inr i))
      simp only [star_trivial] at polynomial_rings_eq_lem_1442 hp0
      by_contra hle
      push Not at hle
      have hqz : (fun i => w (Sum.inl i)) = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        have := hY.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
        simp only [star_trivial] at this
        simp only [IsMatrixMatrixExistsPred26] at hle
        linarith
      have h_norm_lt_hyp_44 : (fun i => w (Sum.inr i)) = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        have := hY.inv.dotProduct_mulVec_pos coeff_ne_zero_of_val_lem
        simp only [star_trivial] at this
        simp only [IsMatrixMatrixExistsPred26, hqz, mulVec_zero, zero_add, dotProduct_zero, add_zero] at hle
        linarith
      apply hw
      funext i
      rcases i with i | i
      · exact congrFun hqz i
      · exact congrFun h_norm_lt_hyp_44 i)
  refine ⟨μ, hμ, fun q d => ?_⟩
  have := h (Sum.elim q d)
  simpa [dotProduct, Fintype.sum_sum_type] using this

theorem matrix_linear_eq_of_matrix_lem_694 {m : Type*} [Fintype m] (M : Matrix (Fin g) m ℝ)
    (N : Matrix m m ℝ) (v : Fin g → ℝ) :
    v ⬝ᵥ ((M * N * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (N *ᵥ (Mᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem det_le_of_matrix_lem_16 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hY : (τ.map Complex.im).PosDef)
    {μ : ℝ} (hμ : 0 < μ)
    (hF : ∀ q d, μ * (q ⬝ᵥ q + d ⬝ᵥ d) ≤ IsMatrixMatrixExistsPred26 (τ.map Complex.re) (τ.map Complex.im) q d) :
    μ ^ g ≤ (matrixMatrixDef_94 γ τ).det := by
  set X := τ.map Complex.re
  set Y := τ.map Complex.im
  set C := γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) with hC
  set D := γ.toBlocks₂₂.map ((↑) : ℤ → ℝ) with hD
  set G : Matrix (Fin g) (Fin g) ℝ := C * Cᵀ + D * Dᵀ with hG
  have h_step_hyp_25874 : ∀ v, v ⬝ᵥ (G *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v) + (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) := by
    intro v
    have hc := matrix_linear_eq_of_matrix_lem_694 C 1 v
    have hd := matrix_linear_eq_of_matrix_lem_694 D 1 v
    rw [mul_one, one_mulVec] at hc hd
    rw [hG, add_mulVec, dotProduct_add, hc, hd]
  have h_supp_mem_hyp_58 : ∀ v, v ⬝ᵥ (matrixMatrixDef_94 γ τ *ᵥ v) = IsMatrixMatrixExistsPred26 X Y (Cᵀ *ᵥ v) (Dᵀ *ᵥ v) := by
    intro v
    show v ⬝ᵥ (((C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ) *ᵥ v) = _
    rw [add_mulVec, dotProduct_add, matrix_linear_eq_of_matrix_lem_694,
      matrix_linear_eq_of_matrix_lem_694, transpose_add, transpose_mul, add_mulVec, ← mulVec_mulVec]
    rfl
  have h_eq_hyp_4382 : (matrixMatrixDef_94 γ τ).IsHermitian := by
    have h1 := (hY.inv.posSemidef.mul_mul_conjTranspose_same (C * X + D)).isHermitian
    have h2 := (hY.posSemidef.mul_mul_conjTranspose_same C).isHermitian
    rw [conjTranspose_eq_transpose_of_trivial] at h1 h2
    exact h1.add h2
  have h_step_hyp_18572 : G.IsHermitian := by
    have h1 := (PosSemidef.one (n := Fin g) (R := ℝ)).mul_mul_conjTranspose_same C
    have h2 := (PosSemidef.one (n := Fin g) (R := ℝ)).mul_mul_conjTranspose_same D
    rw [conjTranspose_eq_transpose_of_trivial, mul_one] at h1 h2
    exact h1.isHermitian.add h2.isHermitian
  have h_step_hyp_23406 : G.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos h_step_hyp_18572 fun v core_arithmetic_eq_lem_15176 => ?_
    rw [star_trivial, h_step_hyp_25874]
    have hc0 : 0 ≤ (Cᵀ *ᵥ v) ⬝ᵥ (Cᵀ *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have core_arithmetic_exists_lem_828 : 0 ≤ (Dᵀ *ᵥ v) ⬝ᵥ (Dᵀ *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    by_contra hle
    push Not at hle
    have hc : Cᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
    have hd : Dᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by linarith)
    apply core_arithmetic_eq_lem_15176
    calc v = (1 : Matrix (Fin g) (Fin g) ℝ) *ᵥ v := (one_mulVec v).symm
      _ = (γ.toBlocks₁₁.map ((↑) : ℤ → ℝ) * Dᵀ - γ.toBlocks₁₂.map ((↑) : ℤ → ℝ) * Cᵀ) *ᵥ v := by
        rw [matrix_linear_eq_of_matrix_lem_518 hγ]
      _ = 0 := by rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd]; simp
  have h_det_le_hyp_4 : 1 ≤ G.det := by
    have h_step_hyp_8710 : G = (Int.castRingHom ℝ).mapMatrix
        (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ) := by
      rw [map_add, map_mul, map_mul]
      simp [hG, hC, hD, RingHom.mapMatrix_apply, transpose_map]
    have hpos := h_step_hyp_23406.det_pos
    rw [h_step_hyp_8710, ← RingHom.map_det] at hpos ⊢
    have hz : 0 < (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ).det := by
      simpa using hpos
    have matrix_linear_eq_lem_13028 : 1 ≤ (γ.toBlocks₂₁ * γ.toBlocks₂₁ᵀ + γ.toBlocks₂₂ * γ.toBlocks₂₂ᵀ).det := hz
    simpa using (Int.cast_le (R := ℝ)).mpr matrix_linear_eq_lem_13028
  have h_eq_hyp_3658 := h_step_hyp_23406.smul hμ
  have h_eq_hyp_4230 : (matrixMatrixDef_94 γ τ - μ • G).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h_eq_hyp_4382.sub h_eq_hyp_3658.isHermitian) fun v => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, h_step_hyp_25874, h_supp_mem_hyp_58]
    linarith [hF (Cᵀ *ᵥ v) (Dᵀ *ᵥ v)]
  have hle := Arithmetic2.PolynomialRingsNs260.det_le_of_matrix_lem_30 h_eq_hyp_3658 h_eq_hyp_4230
  rw [det_smul, Fintype.card_fin] at hle
  calc μ ^ g = μ ^ g * 1 := (mul_one _).symm
    _ ≤ μ ^ g * G.det := mul_le_mul_of_nonneg_left h_det_le_hyp_4 (pow_nonneg hμ.le g)
    _ ≤ _ := hle

theorem det_norm_le_of_matrix_lem_10 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ γ ∈ symplecticGroup (Fin g) ℤ, κ ≤ ‖(matrixMatrixDef_260 γ τ).det‖ := by
  have hY : (τ.map Complex.im).PosDef := hτ.2
  obtain ⟨μ, hμ, hF⟩ := matrix_linear_le_of_matrix_lem_24 (τ.map Complex.re) hY
  have h_det_hyp_46 : 0 < (τ.map Complex.im).det := hY.det_pos
  refine ⟨Real.sqrt ((τ.map Complex.im).det * μ ^ g),
    Real.sqrt_pos.mpr (mul_pos h_det_hyp_46 (pow_pos hμ g)), fun γ hγ => ?_⟩
  have hR := det_le_of_matrix_lem_16 hγ hY hμ hF
  rw [← Real.sqrt_sq (norm_nonneg (matrixMatrixDef_260 γ τ).det), det_norm_eq_of_matrix_lem_6 hγ hτ]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR h_det_hyp_46.le)

end Arithmetic2.AbelianHeights
