import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure CoreArithmeticNs194 (ν : Type) [Fintype ν] where
  map : MatrixStruct42 ν ≃ₗ[ℝ] MatrixStruct42 ν
  det_eq_lem_278 : (ν → ℤ) × (ν → ℤ)
  prop_fld_302 : ∀ l, ∃ l', map (wittSubspaceDef_170 l) = wittSubspaceDef_170 l'
  prop_fld_32 : ∀ l, ∃ l', map.symm (wittSubspaceDef_170 l) = wittSubspaceDef_170 l'
  sym_map : ∀ a b, wittSubspaceDef_82 (map a) (map b) = wittSubspaceDef_82 a b

def CoreArithmeticNs194.MatrixLinearNs1850 (T : CoreArithmeticNs194 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a,
    matrixDef_640 W (T.map a) = A *ᵥ matrixDef_640 Ω a) ∧
    ∀ a, matrixDef_518 Ω a = κ * complex_analytic_prop_lem_48 1 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (matrixDef_518 W) (T.map a)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem inj_exists_lem_2 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem core_arithmetic_eq_of_matrix_lem_852 {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem schemes_curves_eq_of_matrix_lem_28 {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem core_arithmetic_eq_of_matrix_lem_822 (U : Matrix ν ν ℤ) (x : ν → ℝ) :
    matrixDef_856 (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ matrixDef_856 x := by
  funext i
  simp [matrixDef_856, mulVec, dotProduct]

private theorem core_arithmetic_prop_of_matrix_lem_24 {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 :=
    fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_det_eq_lem_116 (h : ComplexAnalyticNs12 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ComplexAnalyticNs12 (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem core_arithmetic_eq_of_matrix_det_lem_46 (h : ComplexAnalyticNs12 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ComplexAnalyticNs12 ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := inj_exists_lem_2 hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_852 h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem matrix_eq_lem_2428 (h : ComplexAnalyticNs12 Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, ComplexAnalyticNs12 W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, matrix_det_eq_lem_116 h hS.neg, ?_⟩
  ext i j
  simp

theorem matrix_eq_of_det_lem_2 (h : ComplexAnalyticNs12 Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, ComplexAnalyticNs12 W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := inj_exists_lem_2 hU
  refine ⟨_, core_arithmetic_eq_of_matrix_det_lem_46 h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, core_arithmetic_eq_of_matrix_lem_852 h2,
    transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem matrix_prop_lem_66 {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : CoreArithmeticNs194 ν, ∀ Ω : Matrix ν ν ℂ, ComplexAnalyticNs12 Ω → T.MatrixLinearNs1850 Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : CoreArithmeticNs194 ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      det_eq_lem_278 := (0, -S.diag)
      prop_fld_302 := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [wittSubspaceDef_170, R, mulVec, dotProduct])⟩
      prop_fld_32 := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (wittSubspaceDef_170 l).2 i + (R *ᵥ (wittSubspaceDef_170 l).1) i = _
        simp [wittSubspaceDef_170, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [wittSubspaceDef_82, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, matrixDef_640 (Ω + S.map (↑)) (T.map a) = matrixDef_640 Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ matrixDef_856 a.1 + matrixDef_856
      (a.2 - R *ᵥ a.1) = Ω *ᵥ matrixDef_856 a.1 + matrixDef_856 a.2
    rw [sub_eq_add_neg, matrix_linear_eq_lem_12696, matrix_linear_eq_lem_2420, core_arithmetic_eq_of_matrix_lem_822, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : matrixDef_640 (Ω + S.map (↑)) (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) = -d := by
    funext i
    simp [matrixDef_640, core_arithmetic_eq_lem_118, T, wittSubspaceDef_170, matrixDef_856, d, mulVec, dotProduct,
      div_eq_inv_mul]
  have h2 : (T.map a + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278).1 = a.1 := by
    funext i
    simp [core_arithmetic_eq_lem_118, T, wittSubspaceDef_170]
  have h3 : ((wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a) : ℝ) : ℂ) = matrixDef_856 a.1 ⬝ᵥ d := by
    simp [wittSubspaceDef_82, core_arithmetic_eq_lem_118, T, wittSubspaceDef_170, matrixDef_856, d, dotProduct, div_eq_inv_mul,
      mul_comm]
  have h4 : matrixSumMatrixDef_28 (Ω + S.map (↑)) (matrixDef_640 Ω a + -d) = matrixSumMatrixDef_28 Ω
    (matrixDef_640 Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := core_arithmetic_prop_of_matrix_lem_24 hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i =>
      (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have core_arithmetic_eq_lem_23628 : 2 • d = fun i => (S i i : ℂ) :=
        funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [core_arithmetic_eq_lem_23628]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (wittSubspaceDef_304 (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← sum_prod_mem_lem_124 k, ← matrix_linear_eq_lem_13108, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, complex_analytic_prop_lem_48, matrixDef_518, matrixDef_518, matrix_linear_eq_lem_7166, hper, h1, h2, h3, h4,
    ← mul_assoc, ← matrix_linear_eq_lem_13108]
  congr 2
  simp

theorem matrix_prop_of_det_lem_6 {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : CoreArithmeticNs194 ν, ∀ Ω : Matrix ν ν ℂ, ComplexAnalyticNs12 Ω →
      T.MatrixLinearNs1850 Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := inj_exists_lem_2 hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := core_arithmetic_eq_of_matrix_lem_852 h1
  have h4 : R' * R = 1 := core_arithmetic_eq_of_matrix_lem_852 h2
  let T : CoreArithmeticNs194 ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      det_eq_lem_278 := 0
      prop_fld_302 := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2),
        Prod.ext (schemes_curves_eq_of_matrix_lem_28 U' l.1).symm (schemes_curves_eq_of_matrix_lem_28 Uᵀ l.2).symm⟩
      prop_fld_32 := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2),
        Prod.ext (schemes_curves_eq_of_matrix_lem_28 U l.1).symm (schemes_curves_eq_of_matrix_lem_28 U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, wittSubspaceDef_82, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, matrixDef_640 ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) =
    (U.map (↑))ᵀ *ᵥ matrixDef_640 Ω a := fun a => by
    change _ *ᵥ matrixDef_856 (R' *ᵥ a.1) + matrixDef_856 (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [core_arithmetic_eq_of_matrix_lem_822, core_arithmetic_eq_of_matrix_lem_822, mulVec_mulVec, Matrix.mul_assoc, core_arithmetic_eq_of_matrix_lem_852 h1,
      Matrix.mul_one, matrixDef_640, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : core_arithmetic_eq_lem_118 2 T.det_eq_lem_278 = 0 := by
      ext i <;> simp [core_arithmetic_eq_lem_118, T, wittSubspaceDef_170]
    have core_arithmetic_eq_lem_23628 : matrixDef_856 (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ matrixDef_640 Ω a = matrixDef_856 a.1 ⬝ᵥ
      matrixDef_640 Ω a := by
      change matrixDef_856 (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [core_arithmetic_eq_of_matrix_lem_822, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, core_arithmetic_eq_of_matrix_lem_852 h1,
        one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : matrixSumMatrixDef_28 ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ matrixDef_640 Ω a) =
      matrixSumMatrixDef_28 Ω (matrixDef_640 Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = wittSubspaceDef_304 ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [schemes_curves_eq_of_matrix_lem_28, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
        dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, complex_analytic_prop_lem_48, h5, add_zero, matrixDef_518, matrixDef_518, hper, core_arithmetic_eq_lem_23628, h7]
    simp [wittSubspaceDef_82, matrix_linear_ne_zero_lem_794]

end CoreArithmeticNs2522

end
