import Proofs.MatrixLinear.GTau2
import Proofs.CoreArithmetic.LDerivEqCont
import Proofs.MatrixLinear.LMatrixLinearNs1762
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Complex Filter Topology Metric
open PureShimura.L NormedSpace
theorem matrix_linear_eq_zero_of_matrix_lem_78 {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := has_deriv_eq_of_matrix_lem_6 x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev ConvexMeasureNs1494 (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem coeff_iff_lem_68 : v ∈ ConvexMeasureNs1494 L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem matrix_linear_ne_zero_lem_444 (hu : u ∈ ConvexMeasureNs1494 L h a) (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h b) : ad L ℝ u *ᵥ v ∈ ConvexMeasureNs1494 L h (a + b) := by
  rw [coeff_iff_lem_68] at *
  rw [matrix_linear_eq_lem_128, hu, core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]
theorem matrix_linear_eq_zero_lem_716 (hu : u ∈ ConvexMeasureNs1494 L h a) (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h b) (e : a + b ≠ 0) : u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v = 0 := by
  have := matrix_eq_lem_1636 (L := L) h u v
  rw [coeff_iff_lem_68.1 hu, coeff_iff_lem_68.1 core_arithmetic_eq_lem_15176, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem matrix_linear_eq_zero_lem_662 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (e : v ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem matrix_linear_iff_of_submodule_lem_24 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (matrix_linear_eq_zero_lem_662 hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem matrix_linear_mem_lem_1232 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (v : Fin n → ℝ) : matrixDef_210 L y *ᵥ matrixDef_210 L y *ᵥ v = v := by
  rw [mulVec_mulVec, matrix_linear_eq_lem_4560 hy.1, one_mulVec]
theorem matrix_linear_eq_lem_4694 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (e : matrixDef_210 L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) = -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, matrix_linear_eq_lem_290, mul_assoc (matrix_linear_mem_lem_2370 L ℝ) (matrixDef_210 L y), matrix_linear_eq_lem_8440 hy.1 h, e, matrix_linear_eq_lem_11984]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem matrix_linear_mem_lem_532 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (e : matrixDef_210 L y *ᵥ h = -h) (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h a) : matrixDef_210 L y *ᵥ v ∈ ConvexMeasureNs1494 L h (-a) := by
  have := (matrix_linear_eq_lem_8440 hy.1).matrix_linear_le_of_matrix_lem_2 h v
  rw [coeff_iff_lem_68.1 core_arithmetic_eq_lem_15176, e, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_smul] at this
  rw [coeff_iff_lem_68, neg_smul, this, neg_neg]

theorem matrix_linear_eq_lem_11270 (hy : y ∈ matrix_linear_nonempty_lem_12 L) (e : matrixDef_210 L y *ᵥ v = -v) : matrixDef_210 L y * exp (-ad L ℝ v) * matrixDef_210 L y = exp (ad L ℝ v) := by
  have h2 := matrix_linear_eq_lem_4560 hy.1
  have := Matrix.exp_conj (matrixDef_210 L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← matrix_linear_eq_lem_11984, ← (matrix_linear_eq_lem_8440 hy.1).matrix_linear_eq_lem_11628 h2, mulVec_neg, e, neg_neg]

variable (L) in
structure CoreArithmeticNs1322 (x h : Fin n → ℝ) : Prop where
  mem : x ∈ matrix_linear_nonempty_lem_12 L
  p : matrixDef_210 L x *ᵥ h = -h
  det_eq_lem_342 : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  IsConvexMeasureLtPred44 : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def submoduleDef_176 (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ ConvexMeasureNs1494 L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace CoreArithmeticNs1322
variable (t : CoreArithmeticNs1322 L x h)
include t
theorem up (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.IsConvexMeasureLtPred44
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, coeff_iff_lem_68.1 core_arithmetic_eq_lem_15176, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h a) (ha : 1 < a) : v = 0 :=
  (t.up core_arithmetic_eq_lem_15176 (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem submodule_abs_mem_lem_42 (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h a) (ha : 0 < a) : v ∈ ConvexMeasureNs1494 L h 1 ⊔ ConvexMeasureNs1494 L h 2⁻¹ := by
  rcases t.up core_arithmetic_eq_lem_15176 ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left core_arithmetic_eq_lem_15176, Submodule.mem_sup_right core_arithmetic_eq_lem_15176]
theorem cont_measurable_norm_eq_lem : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_eq_lem_1910 x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem core_arithmetic_le_lem_14 : ∃ p ∈ ConvexMeasureNs1494 L h 1, ∃ m ∈ ConvexMeasureNs1494 L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.det_eq_lem_342
  have h2 := t.cont_measurable_norm_eq_lem
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ ConvexMeasureNs1494 L h 1 := by
    rw [coeff_iff_lem_68, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ ConvexMeasureNs1494 L h (-1) := by
    rw [coeff_iff_lem_68, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := matrix_linear_eq_lem_128 (L := L) h x r
  rw [h2, ← hr, matrix_linear_eq_zero_lem_986, matrix_linear_eq_zero_lem_986, zero_add] at h3
  have h4 := matrix_linear_eq_lem_128 (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_7480, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem det_eq_lem_278 (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1494 L h 2⁻¹) : v ∈ submoduleDef_176 L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.core_arithmetic_le_lem_14
  have h1 := matrix_linear_eq_lem_128 (L := L) p m v
  have h2 := coeff_iff_lem_68.1 core_arithmetic_eq_lem_15176
  rw [t.matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_ne_zero_lem_444 hp core_arithmetic_eq_lem_15176) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, matrix_linear_eq_zero_lem_1314, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem norm_integral_eq_of_measurable_lem (hy : y ∈ matrix_linear_nonempty_lem_12 L) (e : ad L ℝ h *ᵥ matrixDef_210 L y *ᵥ h = 0) : matrixDef_210 L y *ᵥ h = -h := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 t.mem.2 (matrix_linear_eq_lem_4694 t.mem t.p)
  refine matrix_inj_exists_lem hy ((c.ext' fun a _ v core_arithmetic_eq_lem_15176 => ?_).trans (matrix_linear_eq_lem_11984 h).symm)
  rw [neg_mulVec, core_arithmetic_eq_lem_15176, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (matrixDef_210 L y *ᵥ h) *ᵥ v + a • v ∈ ConvexMeasureNs1494 L h a := add_mem
    (by simpa using matrix_linear_ne_zero_lem_444 (coeff_iff_lem_68.2 (e.trans (zero_smul ℝ _).symm)) (coeff_iff_lem_68.2 core_arithmetic_eq_lem_15176)) (Submodule.smul_mem _ _ (coeff_iff_lem_68.2 core_arithmetic_eq_lem_15176))
  refine matrix_linear_eq_zero_lem_662 hy ?_
  have h2 := matrix_eq_lem_1636 (L := L) h (ad L ℝ (matrixDef_210 L y *ᵥ h) *ᵥ v + a • v) (matrixDef_210 L y *ᵥ v)
  rw [coeff_iff_lem_68.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (matrix_linear_eq_lem_8440 hy.1).matrix_linear_le_of_matrix_lem_2, matrix_linear_mem_lem_1232 hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem polynomial_rings_eq_lem_5700 (hy : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L x) : ∃ b ∈ submoduleDef_176 L h, ∃ a ∈ submoduleDef_176 L h, ∃ y' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L x, matrixDef_210 L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ matrix_linear_nonempty_lem_12 L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 t.mem.2 (matrix_linear_eq_lem_4694 t.mem t.p)
  obtain ⟨_, hw, hk⟩ := matrix_linear_iff_of_submodule_lem_24 hy0 (ConvexMeasureNs1494 L h 1 ⊔ ConvexMeasureNs1494 L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := matrixDef_210 L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => matrix_linear_eq_zero_lem_662 t.mem (by
    have h2 := matrix_linear_mem_lem_532 t.mem t.p (coeff_iff_lem_68.2 (c.matrix_linear_lt_lem_158 s k))
    have h3 := hk _ (t.submodule_abs_mem_lem_42 h2 (neg_pos.2 hs))
    rw [← c.sum_mem_lem_230 k, mulVec_sum (matrix_linear_mem_lem_2370 L ℝ), dotProduct_sum, c.sum_mem_lem_230, Finset.sum_eq_single s
      (fun s' _ e => matrix_linear_eq_zero_lem_716 h2 (coeff_iff_lem_68.2 (c.matrix_linear_lt_lem_158 s' k)) fun h => e (by linarith))
      fun e => by rw [c.matrix_linear_ne_zero_lem_272 e, zero_mulVec, mulVec_zero (matrix_linear_mem_lem_2370 L ℝ), dotProduct_zero]] at h3
    rwa [matrix_linear_eq_lem_2948])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ ConvexMeasureNs1494 L h 1 ⊔ ConvexMeasureNs1494 L h 2⁻¹ := by
    rw [← c.sum_mem_lem_230 k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := coeff_iff_lem_68.2 (c.matrix_linear_lt_lem_158 s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [matrix_linear_eq_lem_7996, matrix_linear_eq_lem_7480, sub_mulVec, add_mulVec, c.matrix_linear_lt_lem_158]
    refine sub_mem ?_ (add_mem (t.submodule_abs_mem_lem_42 (matrix_linear_ne_zero_lem_444 hb h3) (by linarith)) (t.submodule_abs_mem_lem_42 (matrix_linear_ne_zero_lem_444 ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.submodule_abs_mem_lem_42 h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := matrix_linear_eq_zero_lem_662 hy0 (by
    rw [(matrix_linear_eq_lem_8440 hy0.1).matrix_linear_le_of_matrix_lem_2, ← hk', show matrixDef_210 L y *ᵥ k = _ from matrix_linear_mem_lem_1232 hy0 _, matrix_eq_lem_1910 k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, matrix_linear_eq_zero_lem_716 hp hp (by norm_num),
      matrix_linear_eq_zero_lem_716 hp hq (by norm_num), matrix_linear_eq_zero_lem_716 hq hp (by norm_num), matrix_linear_eq_zero_lem_716 hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [matrix_eq_lem_1910, mulVec_smul, coeff_iff_lem_68.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_ne_zero_lem_444 hb ha) (by norm_num), matrix_eq_lem_1910, coeff_iff_lem_68.1 hb]; module
  have matrix_linear_eq_lem_9940 : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, sum_eq_lem_1124 (v := h) (by rw [e1, mulVec_neg, matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986]; simp), e1,
      sum_eq_lem_1124 (by rw [e2, mulVec_neg, matrix_linear_eq_zero_lem_986, neg_zero]), e2]
    abel
  have hν := (core_arithmetic_mem_lem_320 (L := L) b).mul (core_arithmetic_mem_lem_320 ((2 : ℝ) • a))
  have matrix_linear_eq_lem_662 : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [matrix_linear_eq_lem_11984, matrix_linear_eq_lem_11984, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), core_arithmetic_eq_lem_19690, one_mul, core_arithmetic_eq_lem_19690]
  have hy' := cont_mem_lem_18 (-((2 : ℝ) • a)) (cont_mem_lem_18 (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, matrix_eq_lem_1910, coeff_iff_lem_68.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.det_eq_lem_278 ha), _, hy', t.norm_integral_eq_of_measurable_lem hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at matrix_linear_eq_lem_662 ⊢; rw [matrix_linear_eq_lem_662, one_mulVec]⟩
  have matrix_linear_eq_lem_8308 := mul_eq_one_comm.1 matrix_linear_eq_lem_662
  have core_arithmetic_eq_lem_18972 := (hν.core_arithmetic_eq_lem_90 matrix_linear_eq_lem_662).matrix_linear_le_of_matrix_lem_2 (h - (b + a)) k
  rw [h3, mulVec_zero, ← matrix_linear_eq_lem_9940, mulVec_mulVec h, matrix_linear_eq_lem_8308, one_mulVec] at core_arithmetic_eq_lem_18972
  rw [mulVec_mulVec y, (hν.core_arithmetic_eq_lem_90 matrix_linear_eq_lem_662).matrixDef_210 matrix_linear_eq_lem_8308, ← mulVec_mulVec h, ← mulVec_mulVec, matrix_linear_eq_lem_9940, ← hk', ← core_arithmetic_eq_lem_18972]
theorem matrix_exists_lem_156 (hc : ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L x, ∃ Y, matrixDef_210 L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L x) :
    ∃ b ∈ submoduleDef_176 L h, ∃ a ∈ submoduleDef_176 L h, ∃ l ∈ submoduleDef_176 L h, ∃ Y, matrixDef_210 L x *ᵥ Y = -Y ∧ (∀ u ∈ ConvexMeasureNs1494 L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.polynomial_rings_eq_lem_5700 hy
  obtain ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ := hc y' hy'
  have hθ := matrix_linear_eq_lem_8440 t.mem.1
  have h_step_hyp_16452 := matrix_linear_eq_lem_4560 t.mem.1
  have h1 := matrix_linear_eq_lem_11270 t.mem IsConvexMeasureExistsPred82
  have h2 : Z ∈ ConvexMeasureNs1494 L h 0 := by
    have h3 := matrix_linear_eq_zero_of_matrix_lem_78 t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (matrix_linear_eq_lem_4694 t.mem (by rw [mulVec_add, IsConvexMeasureExistsPred82, neg_add])) (by
      rw [matrix_linear_eq_lem_7480, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (core_arithmetic_mem_lem_320 Z).matrixDef_210 (core_arithmetic_eq_lem_19690 _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [matrix_eq_lem_1910, mulVec_add] at h3
    rw [coeff_iff_lem_68]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ ConvexMeasureNs1494 L h 1, ∃ z ∈ ConvexMeasureNs1494 L h 1, w = ad L ℝ u *ᵥ matrixDef_210 L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (matrixDef_210 L x).mulVecLin ⊓ (ConvexMeasureNs1494 L h 0 ⊓ submoduleDef_176 L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using matrix_linear_ne_zero_lem_444 hu (matrix_linear_mem_lem_532 t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show matrixDef_210 L x *ᵥ _ ∈ 𝔩
    rw [hθ.matrix_linear_le_of_matrix_lem_2, matrix_linear_mem_lem_1232 t.mem, matrix_eq_lem_1910]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := matrix_linear_iff_of_submodule_lem_24 t.mem 𝔩 Z
  have h_step_hyp_15832 : ∀ u v, (matrixDef_210 L x *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L x *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.matrix_linear_mem_lem_2370 h_step_hyp_16452]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ (Z - l) = 0 := fun u hu => (h_step_hyp_15832 _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : matrixDef_210 L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (matrix_linear_eq_zero_lem_662 t.mem (by
    have hm : matrixDef_210 L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, IsConvexMeasureExistsPred82, show -Z - matrixDef_210 L x *ᵥ l + (Z - l) = -(matrixDef_210 L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, matrix_linear_mem_lem_1232 t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have core_arithmetic_eq_lem_23628 : ∀ u ∈ ConvexMeasureNs1494 L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => matrix_linear_eq_zero_lem_662 t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ matrix_linear_ne_zero_lem_444 (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [matrix_eq_lem_1636, matrix_linear_eq_lem_2948, matrix_eq_lem_1910 u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ ConvexMeasureNs1494 L h 1, ad L ℝ (Z - l) *ᵥ matrixDef_210 L x *ᵥ u = 0 := fun u hu => by
    have := hθ.matrix_linear_le_of_matrix_lem_2 (Z - l) u
    rwa [core_arithmetic_eq_lem_23628 u hu, mulVec_zero, h5, matrix_linear_eq_lem_11984, neg_mulVec, eq_comm, neg_eq_zero] at this
  have h_dvd_hyp_98 : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [matrix_linear_eq_lem_128, core_arithmetic_eq_lem_23628 u hu, h7 z hz, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.core_arithmetic_le_lem_14
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, core_arithmetic_eq_lem_23628, ?_, ?_, ?_⟩
  · rw [matrix_eq_lem_1910, coeff_iff_lem_68.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, core_arithmetic_eq_lem_23628 p hp, ← matrix_linear_mem_lem_1232 t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ matrix_linear_mem_lem_532 t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((matrix_linear_eq_lem_4996 (Z - l) l).symm.trans (by rw [h_dvd_hyp_98, sum_eq_zero_lem_176]))).symm, ← matrix_linear_eq_lem_7480, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end CoreArithmeticNs1322

end PureShimura.CombinatoricsGraphNs1064.G
