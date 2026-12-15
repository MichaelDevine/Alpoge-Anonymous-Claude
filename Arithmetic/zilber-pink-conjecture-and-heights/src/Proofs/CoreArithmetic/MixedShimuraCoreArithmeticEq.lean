import Proofs.MatrixLinear.MixedShimuraMatrixDetEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura
variable {n : ℕ}

def IsCoreArithmeticEqPred1584 : Prop := ZilberPink → PureShimura.ZilberPink
def IsCoreArithmeticIffPred18 : Prop := ZilberPink → OptimalSubvarieties.IsMatrixLinearEqPred1270 ∧ OptimalSubvarieties.IsMatrixLinearEqPred374

theorem matrix_linear_eq_zero_lem_1398 (L : MatrixMatrixSumStruct n) (R : Type) [Field R] (k : ℕ) (x : Fin n → R) : x ∈ matrixLinearDef_1292 L 0 R k ↔ (k : R) • x = 0 := by
  simp [matrixLinearDef_1292, matrix_det_eq_lem_2, ad, eq_comm]

def coreArithmeticDef_2132 (L : MatrixMatrixSumStruct n) : SchemesCurvesNs262 n where
  L := L
  w := 0
  u := ⊥
  deg := by simp [ad]
  cen := by
    intro x _ _ s hs
    have : s = 0 := by simpa using (matrix_linear_eq_zero_lem_1398 L ℚ 2 s).1 hs
    simp [this]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    exact (matrix_linear_eq_zero_lem_1398 L ℚ 2 x).2 (by simp [this])

theorem core_arithmetic_mem_lem_1060 (L : MatrixMatrixSumStruct n) (J : Fin n → ℝ) (h : J ∈ PureShimura.matrix_linear_nonempty_lem_12 L) : (fun i => -I * J i) ∈ matrix_linear_nonempty_lem_12 (coreArithmeticDef_2132 L) := by
  refine ⟨J, 0, 0, ⟨(matrix_linear_eq_zero_lem_1398 L ℝ 0 J).2 (by simp), fun x _ => ⟨?_, fun hx _ => ?_⟩, ⟨0, fun v core_arithmetic_eq_lem_15176 => ?_⟩, fun s hs => ?_⟩,
    (matrix_linear_eq_zero_lem_1398 L ℝ 1 0).2 (by simp), (matrix_linear_eq_zero_lem_1398 L ℂ 2 0).2 (by simp), ?_⟩
  · show (ad L ℝ J ^ 3) *ᵥ x = -(ad L ℝ J *ᵥ x)
    rw [h.1, neg_mulVec]
  · have := h.2.dotProduct_mulVec_pos hx
    rw [neg_mulVec, dotProduct_neg, star_trivial] at this
    exact neg_pos.1 this
  · have : v = 0 := by simpa using (matrix_linear_eq_zero_lem_1398 L ℝ 1 v).1 core_arithmetic_eq_lem_15176
    simp [this]
  · have : s = 0 := by simpa using (matrix_linear_eq_zero_lem_1398 L ℝ 2 s).1 hs
    simp [this]
  · simp [coreArithmeticDef_2132, ad]

def coreArithmeticDef_1336 : MatrixMatrixSumStruct 5 where
  c := ![!![0,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,2], !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,-1,0; 0,0,1,0,0; 0,0,0,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; -1,0,0,0,0; 0,-1,0,0,0; 0,0,0,1,0], !![0,0,0,0,0; 0,0,0,0,0; 0,1,0,0,0; -1,0,0,0,0; 0,0,-1,0,0],
    !![0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; 0,0,0,0,0; -2,0,0,0,0]]
  alt := by decide
  jac := by decide +kernel

theorem core_arithmetic_eq_lem_18622 (R : Type) [CommRing R] (x y : Fin 5 → R) : ad coreArithmeticDef_1336 R x *ᵥ y = ![0, 0, -x 2 * y 0 + x 3 * y 1 + x 0 * y 2 - x 1 * y 3,
    -x 3 * y 0 - x 2 * y 1 + x 1 * y 2 + x 0 * y 3, -2 * x 4 * y 0 - x 3 * y 2 + x 2 * y 3 + 2 * x 0 * y 4] := by
  ext i; fin_cases i <;> simp [ad, coreArithmeticDef_1336, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem core_arithmetic_eq_zero_lem_888 (R : Type) [CommRing R] (x y : Fin 5 → R) : x ⬝ᵥ matrix_linear_mem_lem_2370 coreArithmeticDef_1336 R *ᵥ y = 6 * x 0 * y 0 - 2 * x 1 * y 1 := by
  have : ∀ i j : Fin 5, (coreArithmeticDef_1336.c i * coreArithmeticDef_1336.c j).trace = if i = 0 ∧ j = 0 then 6 else if i = 1 ∧ j = 1 then -2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_1336, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [matrix_linear_mem_lem_2370, this, mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem core_arithmetic_iff_lem_46 (R : Type) [Field R] (k : ℕ) (x : Fin 5 → R) : x ∈ matrixLinearDef_1292 coreArithmeticDef_1336 ![1,0,0,0,0] R k ↔
    0 = k * x 0 ∧ 0 = k * x 1 ∧ x 2 = k * x 2 ∧ x 3 = k * x 3 ∧ 2 * x 4 = k * x 4 := by
  simp [matrixLinearDef_1292, core_arithmetic_eq_lem_18622, matrix_det_eq_lem_2, funext_iff, Fin.forall_fin_succ]

def coreArithmeticDef_1806 : SchemesCurvesNs262 5 where
  L := coreArithmeticDef_1336
  w := ![1,0,0,0,0]
  u := ⊥
  deg := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have h2 : ∀ y : Fin 5 → ℚ, (2 : Matrix (Fin 5) (Fin 5) ℚ) *ᵥ y = y + y := fun y => by
      rw [← one_add_one_eq_two, add_mulVec, one_mulVec]
    generalize (Pi.single i 1 : Fin 5 → ℚ) = y
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, h2, core_arithmetic_eq_lem_18622, zero_mulVec]
    ext k; fin_cases k <;> simp [vecHead, vecTail] <;> ring
  cen := by
    intro x hx h0 s hs
    rw [core_arithmetic_iff_lem_46] at hx hs; rw [core_arithmetic_eq_zero_lem_888] at h0
    obtain ⟨-, -, a2, a3, polynomial_rings_le_lem_1128⟩ := hx; obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hs
    have : x 0 = 0 := by simpa using h0
    have c0 : s 0 = 0 := by simpa using matrix_linear_eq_lem_4104
    have c1 : s 1 = 0 := by simpa using mvpoly_poly_eq_lem_1986
    have c2 : s 2 = 0 := by push_cast at polynomial_rings_eq_lem_4406; linarith
    have matrix_linear_eq_lem_12938 : s 3 = 0 := by push_cast at polynomial_rings_eq_lem_3516; linarith
    simp [core_arithmetic_eq_lem_18622, this, c0, c1, c2, matrix_linear_eq_lem_12938]
  low := by
    intro x hx
    have : x = 0 := by simpa using hx
    simp [this, matrixLinearDef_1292]

theorem core_arithmetic_eq_lem_18112 : ConvexMeasureNs26 coreArithmeticDef_1806 ![0, 1 / 2, 0, 0, 0] := by
  refine ⟨(core_arithmetic_iff_lem_46 ℝ 0 _).2 (by simp), fun x hx => ?_, ⟨![0,0,0,0,1], fun v core_arithmetic_eq_lem_15176 => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨-, -, a2, a3, polynomial_rings_le_lem_1128⟩ := (core_arithmetic_iff_lem_46 ℝ 0 x).1 hx
    simp only [Nat.cast_zero, zero_mul] at a2 a3 polynomial_rings_le_lem_1128
    have h : ad coreArithmeticDef_1336 ℝ ![0, 1 / 2, 0, 0, 0] *ᵥ x = 0 := by simp [core_arithmetic_eq_lem_18622, a2, a3]
    refine ⟨?_, fun coeff_ne_zero_of_val_lem h0 => ?_⟩
    · show (ad coreArithmeticDef_1336 ℝ _ ^ 3) *ᵥ x = -(ad coreArithmeticDef_1336 ℝ _ *ᵥ x)
      rw [pow_succ, ← mulVec_mulVec, h]; simp
    · show x ⬝ᵥ (matrix_linear_mem_lem_2370 coreArithmeticDef_1336 ℝ * (1 + (2 : ℝ) • ad coreArithmeticDef_1336 ℝ _ ^ 2)) *ᵥ x < 0
      have h_deriv_hyp_28 : x 0 = 0 := by
        have : x ⬝ᵥ matrix_linear_mem_lem_2370 coreArithmeticDef_1336 ℝ *ᵥ matrix_det_eq_lem_2 ℝ ![1,0,0,0,0] = 0 := h0
        rw [core_arithmetic_eq_zero_lem_888] at this; simpa [matrix_det_eq_lem_2] using this
      have h1 : x 1 ≠ 0 := fun h1 => coeff_ne_zero_of_val_lem (by ext k; fin_cases k <;> simp [*]; linarith)
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero,
        core_arithmetic_eq_zero_lem_888, h_deriv_hyp_28]
      have := mul_self_pos.2 h1
      nlinarith
  · obtain ⟨a0, a1, -, -, polynomial_rings_le_lem_1128⟩ := (core_arithmetic_iff_lem_46 ℝ 1 v).1 core_arithmetic_eq_lem_15176
    simp only [Nat.cast_one, one_mul] at a0 a1 polynomial_rings_le_lem_1128
    have h_log_abs_le_hyp_26 : v 4 = 0 := by linarith
    refine ⟨?_, fun coeff_ne_zero_of_val_lem => ?_⟩
    · show ((4 : ℝ) • ad coreArithmeticDef_1336 ℝ _ ^ 2) *ᵥ v = -v
      rw [smul_mulVec, pow_two, ← mulVec_mulVec, core_arithmetic_eq_lem_18622, core_arithmetic_eq_lem_18622]
      ext k; fin_cases k <;> simp [← a0, ← a1, h_log_abs_le_hyp_26] <;> ring
    · show 0 < _ ⬝ᵥ ad coreArithmeticDef_1336 ℝ v *ᵥ ad coreArithmeticDef_1336 ℝ _ *ᵥ v
      rw [core_arithmetic_eq_lem_18622, core_arithmetic_eq_lem_18622]
      have : v 2 ≠ 0 ∨ v 3 ≠ 0 := by
        by_contra hc; push_neg at hc
        exact coeff_ne_zero_of_val_lem (by ext k; fin_cases k <;> simp [← a0, ← a1, h_log_abs_le_hyp_26, hc.1, hc.2])
      simp [dotProduct, Fin.sum_univ_succ]
      rcases this with h | h <;> have := mul_self_pos.2 h <;> nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
  · obtain ⟨-, -, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := (core_arithmetic_iff_lem_46 ℝ 2 s).1 hs
    have c2 : s 2 = 0 := by push_cast at polynomial_rings_eq_lem_4406; linarith
    have matrix_linear_eq_lem_12938 : s 3 = 0 := by push_cast at polynomial_rings_eq_lem_3516; linarith
    show ad coreArithmeticDef_1336 ℝ _ *ᵥ s = 0
    simp [core_arithmetic_eq_lem_18622, c2, matrix_linear_eq_lem_12938]

theorem core_arithmetic_eq_lem_17280 : (matrix_linear_nonempty_lem_12 coreArithmeticDef_1806).Nonempty :=
  ⟨_, _, 0, 0, core_arithmetic_eq_lem_18112, by simp [matrixLinearDef_1292], by simp [matrixLinearDef_1292], rfl⟩

end MixedShimura
