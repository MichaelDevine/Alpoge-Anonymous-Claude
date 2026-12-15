module
public import Proofs.AbelianHeights.MatrixLinearNs12AbelianHeights134

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries WeierstrassCurve Matrix

namespace AbelianHeightsNs510

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev abelianHeightsDef_104 (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  abelianHeightsDef_134.baseChange K

@[simp] lemma abelian_heights_eq_zero_lem_246 : (abelianHeightsDef_104 K).a₁ = 0 := by
  simp [abelianHeightsDef_104, abelianHeightsDef_134, WeierstrassCurve.baseChange]

@[simp] lemma abelian_heights_eq_zero_lem_34 : (abelianHeightsDef_104 K).a₂ = 0 := by
  simp [abelianHeightsDef_104, abelianHeightsDef_134, WeierstrassCurve.baseChange]

@[simp] lemma abelian_heights_eq_zero_lem_188 : (abelianHeightsDef_104 K).a₃ = 0 := by
  simp [abelianHeightsDef_104, abelianHeightsDef_134, WeierstrassCurve.baseChange]

@[simp] lemma abelian_heights_eq_zero_lem_48 : (abelianHeightsDef_104 K).a₄ = -1 := by
  simp [abelianHeightsDef_104, abelianHeightsDef_134, WeierstrassCurve.baseChange]

@[simp] lemma abelian_heights_eq_zero_lem_214 : (abelianHeightsDef_104 K).a₆ = 0 := by
  simp [abelianHeightsDef_104, abelianHeightsDef_134, WeierstrassCurve.baseChange]

lemma abelian_heights_prop_lem_220 {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (abelianHeightsDef_104 K).toAffine.Nonsingular x y) :
    (abelianHeightsDef_104 K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_34, abelian_heights_eq_zero_lem_188, abelian_heights_eq_zero_lem_48,
    abelian_heights_eq_zero_lem_214] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def core_arithmetic_prop_lem_40 {i : K} (hi : i ^ 2 = -1) :
    (abelianHeightsDef_104 K).toAffine.Point → (abelianHeightsDef_104 K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (abelian_heights_prop_lem_220 hi h)

lemma abelian_heights_eq_lem_3030 {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (abelianHeightsDef_104 K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (abelianHeightsDef_104 K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_34, abelian_heights_eq_zero_lem_188,
    abelian_heights_eq_zero_lem_48, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, matrix_linear_eq_zero_lem_1390] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma abelian_heights_eq_lem_1440 {i : K} (hi : i ^ 2 = -1) (P Q : (abelianHeightsDef_104 K).toAffine.Point) :
    core_arithmetic_prop_lem_40 hi (P + Q) = core_arithmetic_prop_lem_40 hi P + core_arithmetic_prop_lem_40 hi Q := by
  have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (abelianHeightsDef_104 K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (abelianHeightsDef_104 K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_188] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (abelianHeightsDef_104 K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_188] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ matrix_linear_eq_zero_lem_1390 (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, abelian_heights_eq_lem_3030 hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, abelian_heights_eq_zero_lem_246,
      abelian_heights_eq_zero_lem_34, abelian_heights_eq_zero_lem_188]
    constructor
    · linear_combination (-(abelianHeightsDef_104 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (abelianHeightsDef_104 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def abelianHeightsDef_596 {i : K} (hi : i ^ 2 = -1) :
    (abelianHeightsDef_104 K).toAffine.Point →+ (abelianHeightsDef_104 K).toAffine.Point :=
  AddMonoidHom.mk' (core_arithmetic_prop_lem_40 hi) (abelian_heights_eq_lem_1440 hi)

lemma abelian_heights_eq_lem_3058 {i : K} (hi : i ^ 2 = -1) (P : (abelianHeightsDef_104 K).toAffine.Point) :
    core_arithmetic_prop_lem_40 hi (core_arithmetic_prop_lem_40 hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_188]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma abelian_heights_eq_lem_1574 {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (abelianHeightsDef_104 K).toAffine.Point) : core_arithmetic_prop_lem_40 hi' P = -core_arithmetic_prop_lem_40 hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, abelian_heights_eq_zero_lem_246, abelian_heights_eq_zero_lem_188]
    exact ⟨trivial, by ring⟩

lemma abelian_heights_eq_lem_2606 {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (abelianHeightsDef_104 K).toAffine.Point) : core_arithmetic_prop_lem_40 hi P = core_arithmetic_prop_lem_40 hj P := by
  subst hij
  rfl

lemma abelian_heights_eq_lem_920 {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma abelian_heights_eq_lem_1044 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : SchemesCurvesStruct92 abelianHeightsDef_134) :
    schemesCurvesDef_452 abelianHeightsDef_134 σ (core_arithmetic_prop_lem_40 hi P) =
      core_arithmetic_prop_lem_40 (abelian_heights_eq_lem_920 σ hi) (schemesCurvesDef_452 abelianHeightsDef_134 σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma abelian_heights_eq_lem_554 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : SchemesCurvesStruct92 abelianHeightsDef_134,
      schemesCurvesDef_452 abelianHeightsDef_134 σ (core_arithmetic_prop_lem_40 hi P) =
        (s : ℤ) • core_arithmetic_prop_lem_40 hi (schemesCurvesDef_452 abelianHeightsDef_134 σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination abelian_heights_eq_lem_920 σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [abelian_heights_eq_lem_1044, abelian_heights_eq_lem_2606 _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [abelian_heights_eq_lem_1044, abelian_heights_eq_lem_2606 _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      abelian_heights_eq_lem_1574 hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma abelian_heights_eq_of_zmod_lem_32 {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma convex_measure_eq_lem_4896 {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 abelianHeightsDef_134}
    (he : IsInjZmodEqZeroPred abelianHeightsDef_134 p e)
    (f : SchemesCurvesStruct92 abelianHeightsDef_134 →+ SchemesCurvesStruct92 abelianHeightsDef_134) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def matrixZmodDef_20 {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 abelianHeightsDef_134}
    (he : IsInjZmodEqZeroPred abelianHeightsDef_134 p e)
    (f : SchemesCurvesStruct92 abelianHeightsDef_134 →+ SchemesCurvesStruct92 abelianHeightsDef_134) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (convex_measure_eq_lem_4896 he f (Pi.single k 1)).choose

lemma abelian_heights_eq_of_zmod_lem_28 {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 abelianHeightsDef_134}
    (he : IsInjZmodEqZeroPred abelianHeightsDef_134 p e)
    (f : SchemesCurvesStruct92 abelianHeightsDef_134 →+ SchemesCurvesStruct92 abelianHeightsDef_134) (a : Fin 2 → ZMod p) :
    e (a ᵥ* matrixZmodDef_20 he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have matrix_eq_zero_lem_168 : a ᵥ* matrixZmodDef_20 he f = a 0 • matrixZmodDef_20 he f 0 + a 1 • matrixZmodDef_20 he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have artin_galois_le_lem_3434 : ∀ k, e (matrixZmodDef_20 he f k) = f (e (Pi.single k 1)) :=
    fun k => (convex_measure_eq_lem_4896 he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], matrix_eq_zero_lem_168,
    map_add, abelian_heights_eq_of_zmod_lem_32, abelian_heights_eq_of_zmod_lem_32, artin_galois_le_lem_3434, artin_galois_le_lem_3434, map_add, abelian_heights_eq_of_zmod_lem_32, abelian_heights_eq_of_zmod_lem_32,
    map_add, map_nsmul, map_nsmul]

lemma abelian_heights_eq_of_zmod_lem {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 abelianHeightsDef_134}
    (he : IsInjZmodEqZeroPred abelianHeightsDef_134 p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    matrixZmodDef_20 he (abelianHeightsDef_596 hi) * matrixZmodDef_20 he (abelianHeightsDef_596 hi) = -1 := by
  have key : ∀ a, a ᵥ* (matrixZmodDef_20 he (abelianHeightsDef_596 hi) * matrixZmodDef_20 he (abelianHeightsDef_596 hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, abelian_heights_eq_of_zmod_lem_28, abelian_heights_eq_of_zmod_lem_28, map_neg]
    exact abelian_heights_eq_lem_3058 hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma abelian_heights_prop_of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : J * J = -1)
    (hp : p % 4 = 3) : MatrixLinearNs2686 J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have h_step_hyp_49946 := congrFun (congrFun matrix_eq_zero_lem_168 0) 0
  have matrix_linear_le_lem_662 := congrFun (congrFun matrix_eq_zero_lem_168 0) 1
  have h_step_hyp_48100 := congrFun (congrFun matrix_eq_zero_lem_168 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100
  have matrix_linear_mem_lem_1702 : J 0 0 + J 1 1 = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination matrix_linear_le_lem_662 : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right coeff_ne_zero_of_val_lem
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h_step_hyp_48100 : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right coeff_ne_zero_of_val_lem
    exact hsq (J 0 0) (by rw [hb] at h_step_hyp_49946; linear_combination h_step_hyp_49946)
  refine ⟨by rw [trace_fin_two]; exact matrix_linear_mem_lem_1702, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + h_step_hyp_49946 - J 0 0 * matrix_linear_mem_lem_1702

lemma abelian_heights_prop_of_zmod_lem_22 (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 abelianHeightsDef_134} (he : IsInjZmodEqZeroPred abelianHeightsDef_134 p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : IsAbelianHeightsExistsPred46 abelianHeightsDef_134 p := by
  refine ⟨e, matrixZmodDef_20 he (abelianHeightsDef_596 hi), he,
    abelian_heights_prop_of_matrix_zmod_lem_2 (abelian_heights_eq_of_zmod_lem he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := abelian_heights_eq_lem_554 σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [abelian_heights_eq_of_zmod_lem_28, abelian_heights_eq_of_zmod_lem_28]
  change schemesCurvesDef_452 _ σ (core_arithmetic_prop_lem_40 hi (e a)) = _ • core_arithmetic_prop_lem_40 hi (e b)
  rw [hs, hab]

end AbelianHeightsNs510

theorem prime_eq_lem_280 : IsAbelianHeightsEqPred50 := by
  intro hT p hp h_le_hyp_6776
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : abelianHeightsDef_134.Δ ≠ 0 := by
    norm_num [abelianHeightsDef_134, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ abelianHeightsDef_134 p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact AbelianHeightsNs510.abelian_heights_prop_of_zmod_lem_22 h_le_hyp_6776 he hi

end Arithmetic2.Variants.MatrixLinearNs12
