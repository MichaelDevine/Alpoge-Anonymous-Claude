import Proofs.Matrix.MatrixSubmoduleLinearMapEq38

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set
open aux_sym_2832 (aux_sym_267)
variable {n : ℕ} {D : aux_sym_2482 n} {y v : aux_sym_3583 n ℝ} {s μ μ₀ : aux_sym_3583 n ℂ} {a c c' : aux_sym_5046 n ℝ} {ι : Type} (ρ : ι → aux_sym_3583 n ℂ) {χ : aux_sym_3583 n ℚ}

def aux_sym_5800 : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem aux_mem_lem_2022 {f g : ι → ℝ} (h : g ∈ aux_sym_5800 ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ aux_sym_5800 ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem aux_mem_lem_2433 (x : ℝ) : (fun _ => x) ∈ aux_sym_5800 ρ := (aux_sym_5800 ρ).algebraMap_mem x
theorem sum_mem_lem_26 {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ aux_sym_5800 ρ) : (fun t => ∑ k, f k t) ∈ aux_sym_5800 ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def aux_sym_5904 : Subalgebra ℝ (ι → aux_sym_5046 n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ aux_sym_5800 ρ}
  mul_mem' h h' i j := sum_mem_lem_26 ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := aux_mem_lem_2433 ρ _
theorem aux_mem_lem_2669 (A : aux_sym_5046 n ℝ) : (fun _ => A) ∈ aux_sym_5904 ρ := fun _ _ => aux_mem_lem_2433 ρ _
theorem aux_mem_lem_1940 {F : ι → aux_sym_5046 n ℝ} (h : F ∈ aux_sym_5904 ρ) (u v : aux_sym_3583 n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ aux_sym_5800 ρ :=
  sum_mem_lem_26 ρ fun i => mul_mem (aux_mem_lem_2433 ρ _) (sum_mem_lem_26 ρ fun j => mul_mem (h i j) (aux_mem_lem_2433 ρ _))
theorem mem_of_linear_map_complex_lem_4 (f : ℂ →ₗ[ℝ] ℝ) (P : aux_sym_5046 n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ aux_sym_5904 ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ aux_sym_5248 D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem aux_mem_lem_2378 {x : ι → aux_sym_3583 n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ aux_sym_5904 ρ) : (fun t => aux_sym_5656 D (x t)) ∈ aux_sym_5904 ρ ∧ (fun t => aux_sym_5656 D (-x t)) ∈ aux_sym_5904 ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((aux_sym_5904 ρ).smul_mem (pow_mem h 2) _), by
    simp only [aux_sym_5656, aux_eq_lem_14178]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((aux_sym_5904 ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def aux_sym_260 (D : aux_sym_2482 n) (x : aux_sym_3583 n ℝ) : aux_sym_3583 n ℝ := AuxNs49 D ℝ *ᵥ x - aux_sym_8248 D ℝ x • aux_decl_221 ℝ D.w
def aux_sym_154 (D : aux_sym_2482 n) (χ : aux_sym_3583 n ℚ) (y x : aux_sym_3583 n ℝ) : ℝ := -(aux_sym_260 D x ⬝ᵥ (aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) *ᵥ aux_sym_260 D x) + aux_sym_8248 D ℝ x ^ 2 +
  aux_decl_221 ℝ χ ⬝ᵥ (ad D.L ℝ (aux_sym_918 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ aux_sym_918 D ℝ *ᵥ x + (aux_sym_3199 D ℝ *ᵥ x) ⬝ᵥ aux_sym_3199 D ℝ *ᵥ x
def aux_sym_929 (D : aux_sym_2482 n) (χ : aux_sym_3583 n ℚ) : aux_sym_5046 n ℝ := aux_sym_9261 D.L ℝ + AuxNs30 D ℝ χ + (aux_sym_3199 D ℝ)ᵀ * aux_sym_3199 D ℝ
theorem aux_eq_lem_14176 (u z : aux_sym_3583 n ℝ) : u ⬝ᵥ aux_sym_929 D χ *ᵥ z = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z - aux_decl_221 ℝ χ ⬝ᵥ ad D.L ℝ (aux_sym_918 D ℝ *ᵥ u) *ᵥ aux_sym_918 D ℝ *ᵥ z +
    (aux_sym_3199 D ℝ *ᵥ u) ⬝ᵥ aux_sym_3199 D ℝ *ᵥ z := by
  rw [aux_sym_929, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, aux_eq_lem_6191, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : AuxNs94 D y) (p : aux_sym_7951 D y (aux_decl_221 ℝ χ))
include h p
theorem aux_lt_lem_236 {x : aux_sym_3583 n ℝ} (z : x ≠ 0) : 0 < aux_sym_154 D χ y x := by
  have a : aux_sym_260 D x ≠ 0 → aux_sym_260 D x ⬝ᵥ (aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) *ᵥ aux_sym_260 D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (aux_lem_419 x) ((G D ℝ 0).smul_mem _ aux_sym_6643))).2 c (by rw [← aux_lem_6188]; exact aux_sym_1099 (aux_sym_9502 h) _)
  have b := p _ (aux_sym_341 x)
  rw [mulVec_mulVec] at b
  have a' : aux_sym_260 D x ⬝ᵥ (aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) *ᵥ aux_sym_260 D x ≤ 0 := (eq_or_ne (aux_sym_260 D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ aux_decl_221 ℝ χ ⬝ᵥ (ad D.L ℝ (aux_sym_918 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ aux_sym_918 D ℝ *ᵥ x :=
    (eq_or_ne (aux_sym_918 D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (aux_sym_3199 D ℝ *ᵥ x) ⬝ᵥ aux_sym_3199 D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (aux_sym_8248 D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [aux_sym_154] at q
  have e0 : aux_sym_260 D x = 0 := by_contra fun e => by linarith [a e]
  rw [aux_sym_260, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show aux_sym_8248 D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← aux_decl_456 (D := D) x, e0, show aux_sym_918 D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (aux_sym_3199 D ℝ *ᵥ x) ⬝ᵥ aux_sym_3199 D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem aux_le_lem_8567 : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * aux_sym_154 D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).exists_forall_le' (f := aux_sym_154 D χ y) (a := 0)
    (Continuous.continuousOn (by unfold aux_sym_154 aux_sym_260 aux_sym_8248; fun_prop)) fun x m => aux_lt_lem_236 h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [aux_sym_154, aux_sym_260, aux_sym_8248]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : aux_sym_3583 n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : aux_sym_260 D (t • u) = t • aux_sym_260 D u := by simp only [aux_sym_260, aux_sym_8248, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : aux_sym_154 D χ y (t • u) = t ^ 2 * aux_sym_154 D χ y u := by
    simp only [aux_sym_154, e1, aux_sym_8248, mulVec_smul, smul_dotProduct, dotProduct_smul, aux_sym_8511, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem det_lem_18 : IsUnit (aux_sym_929 D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (aux_sym_929 D χ).mulVecLin).2 fun z e => by_contra fun c => (aux_lt_lem_236 h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (aux_eq_lem_14176 u z).symm.trans (by rw [show aux_sym_929 D χ *ᵥ z = 0 from e, dotProduct_zero])
  have aux_sym_5270 : ∀ u, aux_sym_9261 D.L ℝ *ᵥ AuxNs49 D ℝ *ᵥ u = aux_sym_9261 D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← aux_decl_456 (D := D) u, mulVec_add, mulVec_add, aux_eq_zero_lem_1544 (aux_sym_341 u), aux_eq_zero_lem_1544 (aux_sym_1112 u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z = 0 := fun u => by
    rw [aux_eq_lem_3627, ← aux_sym_5270, aux_eq_lem_3627]; simpa [aux_eq_zero_lem_1977 (aux_lem_419 u), aux_eq_zero_lem_1359, -mulVec_mulVec] using f (AuxNs49 D ℝ *ᵥ u)
  have t : aux_sym_8248 D ℝ z = 0 := by rw [aux_eq_lem_5002, aux_eq_lem_3627 z, k, mul_zero]
  have m := aux_sym_4026 h.1 (aux_sym_341 z)
  have f1 := f (ad D.L ℝ y *ᵥ aux_sym_918 D ℝ *ᵥ z)
  have f2 := f (aux_sym_3199 D ℝ *ᵥ z)
  rw [k, (aux_lem_15571 m).2.1, (aux_lem_15571 m).2.2, aux_eq_lem_10312] at f1
  rw [k, (aux_sym_8228 (aux_sym_1112 z)).2.1, (aux_sym_8228 (aux_sym_1112 z)).2.2, aux_eq_zero_lem_1359] at f2
  rw [aux_sym_154, aux_sym_260, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_3627, aux_sym_5270, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem aux_lem_7938 (h : AuxNs94 D y) (hc : aux_sym_10576 D.L c) (e : c * c' = 1) (w : c *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, aux_sym_154 D χ (c *ᵥ y) (c *ᵥ x) = aux_sym_154 D χ y x) ∧ cᵀ * aux_sym_929 D χ * c = aux_sym_929 D χ := by
  have p : ∀ x, AuxNs49 D ℝ *ᵥ c *ᵥ x = c *ᵥ AuxNs49 D ℝ *ᵥ x ∧ aux_sym_918 D ℝ *ᵥ c *ᵥ x = c *ᵥ aux_sym_918 D ℝ *ᵥ x ∧ aux_sym_3199 D ℝ *ᵥ c *ᵥ x = aux_sym_3199 D ℝ *ᵥ x := fun x => by
    have := aux_lem_361 (aux_lem_22736 hc w (aux_lem_419 x)) (aux_lem_22736 hc w (aux_sym_341 x)) (aux_lem_22736 hc w (aux_sym_1112 x))
    rwa [← mulVec_add, ← mulVec_add, aux_decl_456, f _ (aux_sym_1112 x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.aux_sym_9261 e]
  refine ⟨fun x => ?_, aux_lem_10768 fun u z => ?_⟩
  · have t : aux_sym_8248 D ℝ (c *ᵥ x) = aux_sym_8248 D ℝ x := by rw [aux_eq_lem_5002, aux_eq_lem_5002, ← k x, w]
    have g : aux_sym_260 D (c *ᵥ x) = c *ᵥ aux_sym_260 D x := by rw [aux_sym_260, aux_sym_260, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [aux_sym_154, t, g, p, hc.aux_sym_2332 e, ← mulVec_mulVec, ← hc.aux_sym_1028, k, f _ (aux_sym_2047 (aux_sym_341 x) (aux_sym_4026 h.1 (aux_sym_341 x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [aux_eq_lem_14176, p, k, ← hc.aux_sym_1028, f _ (aux_sym_2047 (aux_sym_341 u) (aux_sym_341 z))]
theorem aux_sym_313 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (AuxNs49 D ℂ *ᵥ aux_sym_6220 D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (aux_sym_918 D ℂ *ᵥ aux_sym_6220 D y v s) = v ∧ reLm ∘ (aux_sym_3199 D ℂ *ᵥ aux_sym_6220 D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := complex_eq_lem_154 h aux_sym_6589 hs
  rw [a, b, c, complex_eq_lem_673, complex_eq_lem_673]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [aux_sym_135, aux_decl_221]
theorem aux_sym_472 {y' : aux_sym_3583 n ℝ} {s' : aux_sym_3583 n ℂ} (h : AuxNs94 D y) (h' : AuxNs94 D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : auxDef_4889 D μ₀ a)
    (e : aux_sym_267 a *ᵥ aux_sym_6220 D y 0 s = aux_sym_6220 D y' 0 s') : (aux_sym_5656 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w ∧
      (aux_sym_5656 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [eq_of_complex_lem_99 h hs, eq_of_complex_lem_99 h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← complex_eq_lem_705, eq_of_matrix_lem_338, eq_of_matrix_lem_338, aux_sym_10901 b.2.2.1 hs] at e
  have m := sub_mem (mem_of_linear_map_complex_lem_5 reLm hs) (mem_of_linear_map_complex_lem_5 reLm hs')
  have m' := sub_mem (mem_of_linear_map_complex_lem_5 imLm hs) (mem_of_linear_map_complex_lem_5 imLm hs')
  have e1 : a *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [aux_sym_135] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [aux_sym_135] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have aux_sym_7858 := aux_sym_10576.aux_sym_1028 b.2.1 y (aux_decl_221 ℝ D.w)
  rw [e1, e2] at aux_sym_7858
  simp only [aux_eq_lem_3853 (k := 0) h.1, aux_eq_lem_3853 (k := 0) h'.1, aux_eq_lem_3853 m', aux_sym_5935, add_mulVec, mulVec_add, mulVec_smul, aux_sym_6960 m' m, h'.2.2.2 t m] at aux_sym_7858
  have aux_sym_755 : u = 0 := by simpa using aux_sym_7858
  simp only [← mulVec_mulVec, e1, e2, aux_sym_755, aux_sym_5656, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, aux_eq_lem_3853 m,
    aux_sym_6960 m m, aux_eq_lem_10312 t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ aux_sym_8060 D) (q : μ ∈ aux_sym_94 D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖aux_sym_267 a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, aux_sym_6589, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 q
  have hy := aux_sym_7783.aux_lem_276 m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_nhds_lem_3 (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := aux_le_lem_8567 (χ := χ) hy p
  have u := det_lem_18 (χ := χ) hy p
  let ρ := fun a : {a // auxDef_4889 D (aux_sym_6220 D y₀ v₀ s₀) a} => aux_sym_267 a.1 *ᵥ aux_sym_6220 D y v s
  have k : ∀ a, ∃ c c' : aux_sym_5046 n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * aux_sym_154 D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (AuxNs49 D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (aux_sym_929 D χ)⁻¹ * (c'ᵀ * aux_sym_929 D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (aux_sym_918 D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (aux_sym_3199 D ℂ *ᵥ ρ a) → a.1 = aux_sym_5656 D v' * aux_sym_5656 D (-t) * c * aux_sym_5656 D (-v) ∧
          a.1⁻¹ = aux_sym_5656 D v * c' * aux_sym_5656 D t * aux_sym_5656 D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (complex_iff_lem_17 h aux_sym_6589 hs).1 (aux_mem_lem_2342 a.2 q)
    obtain ⟨c0, c1, c2⟩ := aux_sym_313 (aux_sym_7783.aux_lem_276 m') b' d'
    have A := aux_sym_2164 (aux_lem_33257 h aux_sym_6589 hs (neg_mem b')) (aux_sym_2164 a.2 (aux_lem_33257 h aux_sym_6589 hs b))
    have T := sub_mem (mem_of_linear_map_complex_lem_5 reLm d) (mem_of_linear_map_complex_lem_5 reLm d')
    have C := aux_sym_2164 (aux_sym_2470 h aux_sym_6589 hs T) A
    obtain ⟨w, z⟩ := aux_sym_472 hy (aux_sym_7783.aux_lem_276 m') d d' A (by
      rw [aux_lem_7235, aux_lem_7235, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_7533 hy b d, e, aux_sym_5037 (aux_sym_7783.aux_lem_276 m') b' d'])
    generalize hc : aux_sym_5656 D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', aux_sym_7635⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := aux_lem_7938 (χ := χ) hy C.2.1 aux_sym_7635 w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, aux_sym_7635, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * aux_sym_929 D χ = aux_sym_929 D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, aux_sym_7635, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have aux_sym_4725 := mul_eq_one_comm.1 aux_sym_7635
    have aux_sym_7167 := (aux_eq_lem_11675 b).2.1
    have aux_sym_4350 := (aux_eq_lem_11675 b').2.1
    have aux_sym_725 := mul_eq_one_comm.1 (aux_eq_lem_11675 T).2.1
    subst hc
    generalize aux_sym_5656 D v = X, aux_sym_5656 D (-v) = X', aux_sym_5656 D v' = Y, aux_sym_5656 D (-v') = Y', aux_sym_5656 D (-(_ - _)) = Z', aux_sym_5656 D (_ - _) = Z at aux_sym_4725 aux_sym_7167 aux_sym_4350 aux_sym_725 ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * aux_sym_7167) - aux_sym_4350 * a.1 * X * X' - Y * aux_sym_725 * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * aux_sym_4725 * X' + aux_sym_7167 - X * c' * Z * Y' * a.1 * aux_sym_7167)⟩
  choose c c' aux_sym_5336 aux_sym_5555 aux_sym_3657 using k
  have Y := mem_of_linear_map_complex_lem_4 (D := D) ρ (-imLm) (AuxNs49 D ℂ)
  have V := aux_mem_lem_2378 ρ (mem_of_linear_map_complex_lem_4 (D := D) ρ ((2 : ℝ) • reLm) (aux_sym_918 D ℂ))
  have T := aux_mem_lem_2378 (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (aux_sym_3199 D ℂ *ᵥ ρ a)) (by
    simp only [aux_sym_6328]; exact sub_mem (aux_mem_lem_2669 ρ _) (mem_of_linear_map_complex_lem_4 ρ _ _))
  have n1 : c' ∈ aux_sym_5904 ρ := fun i j => aux_mem_lem_2022 ρ (add_mem (one_mem _) (mul_mem (aux_mem_lem_2433 ρ ε) (add_mem (add_mem (add_mem (neg_mem (aux_mem_lem_1940 ρ
    (mul_mem (aux_mem_lem_2669 ρ _) (add_mem (one_mem _) ((aux_sym_5904 ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (aux_mem_lem_2433 ρ _))
      (aux_mem_lem_1940 ρ (mul_mem (aux_mem_lem_2669 ρ _) Y) _ _)) (aux_mem_lem_2433 ρ _)))) fun a => aux_sym_5336 a i j
  have aux_sym_6544 : c ∈ aux_sym_5904 ρ := (congrArg (· ∈ aux_sym_5904 ρ) (funext aux_sym_5555)).mpr
    (mul_mem (aux_mem_lem_2669 ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ aux_sym_5904 ρ from fun i j => n1 j i) (aux_mem_lem_2669 ρ _)))
  have aux_sym_1186 := (congrArg (· ∈ aux_sym_5904 ρ) (funext fun a => (aux_sym_3657 a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) aux_sym_6544) (aux_mem_lem_2669 ρ _))
  have aux_sym_9071 := (congrArg (· ∈ aux_sym_5904 ρ) (funext fun a => (aux_sym_3657 a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (aux_mem_lem_2669 ρ _) n1) T.1) V.2)
  have aux_sym_1303 : ∀ f ∈ aux_sym_5800 ρ, (fun a => |f a|) ∈ aux_sym_5800 ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := sum_mem_lem_26 ρ fun p : Fin n × Fin n => add_mem (aux_sym_1303 _ (aux_sym_1186 p.1 p.2)) (aux_sym_1303 _ (aux_sym_9071 p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def aux_decl_700 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) : Subgroup (aux_sym_5527 n) where
  carrier := {γ | auxDef_4889 D μ₀ (aux_sym_7426 ℝ γ)}
  mul_mem' a b := (congrArg (auxDef_4889 D μ₀) (aux_eq_lem_4990 _ _)).mpr (aux_sym_2164 a b)
  one_mem' := (congrArg (auxDef_4889 D μ₀) aux_eq_lem_9070).mpr aux_lem_2885
  inv_mem' a := (congrArg (auxDef_4889 D μ₀) (inv_eq_right_inv (aux_eq_lem_10532 _).1)).mp (aux_lem_273 a)
theorem iff_of_subgroup_lem_8 {Γ : Subgroup (aux_sym_5527 n)} : AuxNs326 D μ₀ Γ ↔ Γ ≤ aux_decl_700 D μ₀ ∧ (Γ.subgroupOf (aux_decl_700 D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (aux_decl_700 D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (aux_decl_700 D μ₀ ⧸ Γ.subgroupOf (aux_decl_700 D μ₀)) := .of_surjective
      (fun t : (aux_decl_700 D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (aux_decl_700 D μ₀).mul_mem γ.2 ((aux_decl_700 D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : aux_decl_700 D μ₀ ⧸ Γ.subgroupOf (aux_decl_700 D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (aux_decl_700 D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem aux_decl_416 : auxDef_11238 := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨aux_sym_2164 a b, aux_lem_273 a⟩, fun μ q => ⟨fun s m => ?_, complex_eq_lem_223 h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, aux_sym_6589, hs, rfl⟩ := h₀
    exact of_complex_lem_550 h aux_sym_6589 hs m q
  obtain ⟨-, a⟩ := iff_of_subgroup_lem_8.1 a
  obtain ⟨-, b⟩ := iff_of_subgroup_lem_8.1 b
  refine ⟨(Γ.subgroupOf (aux_decl_700 D μ₀) ⊓ Γ'.subgroupOf (aux_decl_700 D μ₀)).normalCore.map (aux_decl_700 D μ₀).subtype, ?_,
    iff_of_subgroup_lem_8.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (aux_decl_700 D μ₀) ⊓ Γ'.subgroupOf (aux_decl_700 D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (aux_decl_700 D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end AuxNs1671.S
