module
public import Proofs.Weierstrass.WeierstrassPrime

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 WeierstrassCurve Matrix

namespace WeierstrassMatrixNs

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev weierstrassDef_8 (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  weierstrassDef_10.baseChange K

@[simp] lemma aux_eq_zero_lem_2147 : (weierstrassDef_8 K).a₁ = 0 := by
  simp [weierstrassDef_8, weierstrassDef_10, WeierstrassCurve.baseChange]

@[simp] lemma aux_eq_zero_lem_286 : (weierstrassDef_8 K).a₂ = 0 := by
  simp [weierstrassDef_8, weierstrassDef_10, WeierstrassCurve.baseChange]

@[simp] lemma aux_eq_zero_lem_1657 : (weierstrassDef_8 K).a₃ = 0 := by
  simp [weierstrassDef_8, weierstrassDef_10, WeierstrassCurve.baseChange]

@[simp] lemma aux_eq_lem_3053 : (weierstrassDef_8 K).a₄ = -1 := by
  simp [weierstrassDef_8, weierstrassDef_10, WeierstrassCurve.baseChange]

@[simp] lemma aux_eq_zero_lem_1906 : (weierstrassDef_8 K).a₆ = 0 := by
  simp [weierstrassDef_8, weierstrassDef_10, WeierstrassCurve.baseChange]

lemma aux_lem_10324 {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (weierstrassDef_8 K).toAffine.Nonsingular x y) :
    (weierstrassDef_8 K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [aux_eq_zero_lem_2147, aux_eq_zero_lem_286, aux_eq_zero_lem_1657, aux_eq_lem_3053,
    aux_eq_zero_lem_1906] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def aux_decl_301 {i : K} (hi : i ^ 2 = -1) :
    (weierstrassDef_8 K).toAffine.Point → (weierstrassDef_8 K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (aux_lem_10324 hi h)

lemma aux_lem_31104 {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (weierstrassDef_8 K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (weierstrassDef_8 K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have aux_sym_8999 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, aux_eq_zero_lem_2147, aux_eq_zero_lem_286, aux_eq_zero_lem_1657,
    aux_eq_lem_3053, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, aux_sym_8999] using hc)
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


lemma aux_eq_lem_7215 {i : K} (hi : i ^ 2 = -1) (P Q : (weierstrassDef_8 K).toAffine.Point) :
    aux_decl_301 hi (P + Q) = aux_decl_301 hi P + aux_decl_301 hi Q := by
  have aux_sym_8999 : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassDef_8 K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (weierstrassDef_8 K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, aux_eq_zero_lem_2147, aux_eq_zero_lem_1657] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (weierstrassDef_8 K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, aux_eq_zero_lem_2147, aux_eq_zero_lem_1657] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ aux_sym_8999 (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, aux_lem_31104 hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, aux_eq_zero_lem_2147,
      aux_eq_zero_lem_286, aux_eq_zero_lem_1657]
    constructor
    · linear_combination (-(weierstrassDef_8 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (weierstrassDef_8 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def auxDef_9801 {i : K} (hi : i ^ 2 = -1) :
    (weierstrassDef_8 K).toAffine.Point →+ (weierstrassDef_8 K).toAffine.Point :=
  AddMonoidHom.mk' (aux_decl_301 hi) (aux_eq_lem_7215 hi)

lemma aux_eq_lem_15644 {i : K} (hi : i ^ 2 = -1) (P : (weierstrassDef_8 K).toAffine.Point) :
    aux_decl_301 hi (aux_decl_301 hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, aux_eq_zero_lem_2147, aux_eq_zero_lem_1657]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma aux_eq_lem_7974 {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (weierstrassDef_8 K).toAffine.Point) : aux_decl_301 hi' P = -aux_decl_301 hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, aux_eq_zero_lem_2147, aux_eq_zero_lem_1657]
    exact ⟨trivial, by ring⟩

lemma aux_eq_lem_13593 {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (weierstrassDef_8 K).toAffine.Point) : aux_decl_301 hi P = aux_decl_301 hj P := by
  subst hij
  rfl

lemma eq_of_alg_hom_lem_78 {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma of_alg_hom_lem_80 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : auxDef_4766 weierstrassDef_10) :
    aux_sym_5431 weierstrassDef_10 σ (aux_decl_301 hi P) =
      aux_decl_301 (eq_of_alg_hom_lem_78 σ hi) (aux_sym_5431 weierstrassDef_10 σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma exists_of_alg_hom_lem_3 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : auxDef_4766 weierstrassDef_10,
      aux_sym_5431 weierstrassDef_10 σ (aux_decl_301 hi P) =
        (s : ℤ) • aux_decl_301 hi (aux_sym_5431 weierstrassDef_10 σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination eq_of_alg_hom_lem_78 σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [of_alg_hom_lem_80, aux_eq_lem_13593 _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [of_alg_hom_lem_80, aux_eq_lem_13593 _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      aux_eq_lem_7974 hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma eq_of_zmod_lem_249 {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma aux_sym_7249 {e : (Fin 2 → ZMod p) →+ auxDef_4766 weierstrassDef_10}
    (he : weierstrassZmodDef_3 weierstrassDef_10 p e)
    (f : auxDef_4766 weierstrassDef_10 →+ auxDef_4766 weierstrassDef_10) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def matrixZmodDef_38 {e : (Fin 2 → ZMod p) →+ auxDef_4766 weierstrassDef_10}
    (he : weierstrassZmodDef_3 weierstrassDef_10 p e)
    (f : auxDef_4766 weierstrassDef_10 →+ auxDef_4766 weierstrassDef_10) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (aux_sym_7249 he f (Pi.single k 1)).choose

lemma eq_of_zmod_lem_225 {e : (Fin 2 → ZMod p) →+ auxDef_4766 weierstrassDef_10}
    (he : weierstrassZmodDef_3 weierstrassDef_10 p e)
    (f : auxDef_4766 weierstrassDef_10 →+ auxDef_4766 weierstrassDef_10) (a : Fin 2 → ZMod p) :
    e (a ᵥ* matrixZmodDef_38 he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have aux_sym_5952 : a ᵥ* matrixZmodDef_38 he f = a 0 • matrixZmodDef_38 he f 0 + a 1 • matrixZmodDef_38 he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have aux_sym_10077 : ∀ k, e (matrixZmodDef_38 he f k) = f (e (Pi.single k 1)) :=
    fun k => (aux_sym_7249 he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], aux_sym_5952,
    map_add, eq_of_zmod_lem_249, eq_of_zmod_lem_249, aux_sym_10077, aux_sym_10077, map_add, eq_of_zmod_lem_249, eq_of_zmod_lem_249,
    map_add, map_nsmul, map_nsmul]

lemma eq_of_zmod_lem_35 {e : (Fin 2 → ZMod p) →+ auxDef_4766 weierstrassDef_10}
    (he : weierstrassZmodDef_3 weierstrassDef_10 p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    matrixZmodDef_38 he (auxDef_9801 hi) * matrixZmodDef_38 he (auxDef_9801 hi) = -1 := by
  have key : ∀ a, a ᵥ* (matrixZmodDef_38 he (auxDef_9801 hi) * matrixZmodDef_38 he (auxDef_9801 hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, eq_of_zmod_lem_225, eq_of_zmod_lem_225, map_neg]
    exact aux_eq_lem_15644 hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma of_matrix_zmod_lem_2 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : J * J = -1)
    (hp : p % 4 = 3) : AuxNs6298 J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have h_step_44196 := congrFun (congrFun aux_sym_5952 0) 0
  have aux_sym_3145 := congrFun (congrFun aux_sym_5952 0) 1
  have h_step_42554 := congrFun (congrFun aux_sym_5952 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h_step_44196 aux_sym_3145 h_step_42554
  have aux_sym_6778 : J 0 0 + J 1 1 = 0 := by
    by_contra aux_sym_8036
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination aux_sym_3145 : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right aux_sym_8036
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h_step_42554 : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right aux_sym_8036
    exact hsq (J 0 0) (by rw [hb] at h_step_44196; linear_combination h_step_44196)
  refine ⟨by rw [trace_fin_two]; exact aux_sym_6778, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + h_step_44196 - J 0 0 * aux_sym_6778

lemma of_zmod_lem_202 (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ auxDef_4766 weierstrassDef_10} (he : weierstrassZmodDef_3 weierstrassDef_10 p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : weierstrassDef_14 weierstrassDef_10 p := by
  refine ⟨e, matrixZmodDef_38 he (auxDef_9801 hi), he,
    of_matrix_zmod_lem_2 (eq_of_zmod_lem_35 he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := exists_of_alg_hom_lem_3 σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [eq_of_zmod_lem_225, eq_of_zmod_lem_225]
  change aux_sym_5431 _ σ (aux_decl_301 hi (e a)) = _ • aux_decl_301 hi (e b)
  rw [hs, hab]

end WeierstrassMatrixNs

theorem aux_lem_32815 : auxDef_724 := by
  intro hT p hp h_step_24319
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : weierstrassDef_10.Δ ≠ 0 := by
    norm_num [weierstrassDef_10, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ weierstrassDef_10 p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact WeierstrassMatrixNs.of_zmod_lem_202 h_step_24319 he hi

end aux_sym_5167.AuxNs105.aux_sym_66
