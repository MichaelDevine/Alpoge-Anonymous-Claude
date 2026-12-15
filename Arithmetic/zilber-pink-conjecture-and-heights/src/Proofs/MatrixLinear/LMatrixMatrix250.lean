import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.MatrixLinear.LMatrixLinearNs1762

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def matrixMatrixDef_250 (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)
variable (L) in
def MatrixLinearNs2128 (y H : Fin n → ℝ) : Prop := matrixDef_210 L y *ᵥ H = -H
theorem matrix_linear_eq_lem_7748 (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [matrix_linear_eq_lem_128, a, c, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]
theorem det_eq_lem_278 {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem matrix_linear_iff_lem_1210 : MatrixLinearNs2128 L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [MatrixLinearNs2128, matrixDef_210, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ matrix_linear_nonempty_lem_12 L)
include h
theorem matrix_linear_eq_lem_5762 : (matrixMatrixDef_250 L y).PosDef := h.2
theorem coeff_abs_eq_zero_lem (v : Fin n → ℝ) : matrixDef_210 L y *ᵥ matrixDef_210 L y *ᵥ v = v := by rw [mulVec_mulVec, matrix_linear_eq_lem_4560 h.1, one_mulVec]
theorem matrix_linear_eq_lem_3284 : (matrixDef_210 L y)ᵀ * matrix_linear_mem_lem_2370 L ℝ = matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y := by
  linear_combination (norm := noncomm_ring) (matrix_linear_eq_lem_8440 h.1).matrix_linear_mem_lem_2370 (matrix_linear_eq_lem_4560 h.1) * matrixDef_210 L y - (matrixDef_210 L y)ᵀ * matrix_linear_mem_lem_2370 L ℝ * matrix_linear_eq_lem_4560 h.1
theorem matrix_linear_eq_zero_lem_332 (e : matrixDef_210 L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := det_eq_lem_278 (by rw [← neg_mulVec, ← matrix_linear_eq_lem_13400 h.1, ← mulVec_mulVec, e])
theorem matrix_linear_eq_lem_5566 (w : Fin n → ℝ) : MatrixLinearNs2128 L y (ad L ℝ y *ᵥ w) := by rw [MatrixLinearNs2128, mulVec_mulVec, matrix_linear_eq_lem_8808 h.1, neg_mulVec]
theorem MatrixLinearNs2128.norm_sum_le_lem (p : MatrixLinearNs2128 L y H) : matrixDef_210 L y * ad L ℝ H = -(ad L ℝ H * matrixDef_210 L y) := by rw [matrix_linear_eq_lem_8440 h.1, p, matrix_linear_eq_lem_11984, neg_mul]
theorem MatrixLinearNs2128.sym (p : MatrixLinearNs2128 L y H) : (ad L ℝ H)ᵀ * matrixMatrixDef_250 L y = matrixMatrixDef_250 L y * ad L ℝ H := by
  rw [matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) matrix_linear_mem_lem_2370 L ℝ * p.norm_sum_le_lem h - matrix_linear_eq_lem_290 (L := L) H * matrixDef_210 L y
theorem MatrixLinearNs2128.norm_le_of_matrix_abs_lem_2 (p : MatrixLinearNs2128 L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ matrixDef_210 L y *ᵥ v = -m • matrixDef_210 L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.norm_sum_le_lem h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem MatrixLinearNs2128.le (p : MatrixLinearNs2128 L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ matrixDef_478 L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, rfl⟩
      exact ⟨_, add_le_add a1 mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_7748 a2 polynomial_rings_eq_lem_4406⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.matrix_linear_eq_zero_lem_204 a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.matrix_linear_eq_zero_lem_1474 (p.norm_le_of_matrix_abs_lem_2 h e)
  nth_rw 1 [matrixDef_210] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.matrix_linear_eq_zero_lem_204 e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← coeff_abs_eq_zero_lem h v, ← r, mulVec_zero])

omit h
variable (L) in
def sumDef (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ matrixDef_210 L y *ᵥ e
variable (L) in
structure MatrixLinearNs2470 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  polynomialRingsDef_124 : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ matrixDef_210 L y *ᵥ e j = 0)
  IsCombinatoricsGraphLtPred14 : ∀ i, ad L ℝ (y - ∑ j, (e j + matrixDef_210 L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ matrixDef_210 L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem sum_exists_lem_280 (e : Fin n → ℝ) : MatrixLinearNs2128 L y (sumDef L y e) := by
  rw [MatrixLinearNs2128, sumDef, mulVec_smul, (matrix_linear_eq_lem_8440 h.1).matrix_linear_le_of_matrix_lem_2, coeff_abs_eq_zero_lem h, matrix_eq_lem_1910, smul_neg]

theorem spec (p : MatrixLinearNs2128 L y H) (c : MatrixLinearNs1762 (matrixMatrixDef_250 L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    MatrixLinearNs2470 L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • sumDef L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [matrix_eq_zero_lem_168]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => matrix_eq_zero_lem_168 a ▸ c.matrix_linear_lt_lem_158 a y
  have f2 : ∀ a, matrixDef_210 L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.absDef_436 c (φ := Neg.neg) (fun _ _ _ e => p.norm_le_of_matrix_abs_lem_2 h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, matrix_eq_lem_2460, Function.comp_def, neg_inj] at this
    rw [← matrix_eq_zero_lem_168, ← matrix_eq_zero_lem_168]; exact this.symm
  have linear_recurrence_eq_lem_836 : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.absDef_436 c (φ := (β + ·)) (fun _ _ _ e' => matrix_linear_eq_lem_7748 e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← matrix_eq_zero_lem_168]; exact this
  have linear_recurrence_eq_lem_96 : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← matrix_eq_zero_lem_168, c.matrix_linear_ne_zero_lem_272 m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (matrix_linear_eq_zero_lem_332 h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [matrix_eq_lem_1910 y, matrix_linear_eq_lem_7480, add_mulVec, mulVec_neg, mulVec_add, linear_recurrence_eq_lem_836 _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, matrix_eq_lem_1910 (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, linear_recurrence_eq_lem_96 _ m, sum_eq_zero_lem_176, zero_mulVec]
  have linear_recurrence_iff_lem_14 : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.sum_mem_lem_230 y, mulVec_sum]
    simp only [matrix_eq_zero_lem_168]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [linear_recurrence_eq_lem_96 _ m, mulVec_zero]
  have matrix_linear_eq_zero_lem_944 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = sumDef L y (J a) := fun a => by
    rw [sumDef, f2, mulVec_sub, matrix_eq_lem_1910 y, matrix_eq_lem_1910 y, linear_recurrence_iff_lem_14, linear_recurrence_iff_lem_14, neg_neg a, matrix_eq_lem_1910 (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.sum_mem_lem_230 y), mulVec_sum]
    · simp only [matrix_eq_zero_lem_168, c.matrix_linear_exists_lem_20 (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (linear_recurrence_eq_lem_96 a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (linear_recurrence_eq_lem_96 _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have mvpolyPolyIdealDef_138 : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (mvpolyPolyIdealDef_138 i) (mvpolyPolyIdealDef_138 j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (mvpolyPolyIdealDef_138 i).ne')
  · have k := linear_recurrence_eq_lem_836 (sumDef L y (J i)) 0 i (by rw [sumDef, f2, mulVec_smul, matrix_linear_eq_lem_7748 (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [matrix_eq_lem_1910, ← matrix_linear_eq_zero_lem_944, matrix_linear_iff_lem_1210.1 (show MatrixLinearNs2128 L y (J i - J (-i)) by rw [MatrixLinearNs2128, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.matrix_linear_eq_zero_lem_1474 (f1 _), c.matrix_linear_eq_zero_lem_204 (f1 _) (by linarith [mvpolyPolyIdealDef_138 i] : -i.1 < i.1).ne, sub_zero, sub_zero, matrix_linear_eq_zero_lem_944, sumDef, matrix_linear_eq_zero_lem_1314, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, matrix_eq_lem_1910 H, mulVec_neg, matrix_linear_iff_lem_1210.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, matrix_linear_eq_zero_lem_944] at this
    exact this

end PureShimura.L
