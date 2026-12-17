import Mathlib
import Proofs.Matrix.MatrixSubmoduleLinearMap92
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem aux_eq_lem_5611 (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem eq_of_matrix_lem_744 (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (aux_sym_4062 A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, aux_sym_4062, aux_eq_lem_5611]
theorem eq_of_matrix_lem_72 (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * aux_sym_4062 A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, aux_sym_4062, mul_comm (y _ _), aux_eq_lem_5611, mul_comm (l _)]
theorem aux_eq_lem_15563 (A : Matrix k m ℚ) (B : Matrix m n ℚ) : aux_sym_4062 (A * B) = aux_sym_4062 A * aux_sym_4062 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_eq_of_matrix_lem_8 [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((aux_sym_4062 (μ.map l))ᵀ * aux_sym_4062 A).trace = l (μᵀ * aux_sym_4062 A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (aux_sym_4062 Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, aux_sym_4062]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, eq_of_matrix_lem_72, ← h1, aux_eq_lem_15563]
  rfl
theorem matrix_linear_map_eq_lem_4 [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (aux_sym_4062 x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem eq_of_linear_map_lem_85 (l : ℝ →ₗ[ℚ] ℚ) (b : aux_sym_8656 g r ℚ) (y : aux_sym_8656 g r ℝ) : (aux_sym_6869 (aux_sym_4062 b) y).map l = aux_sym_6869 b (y.map l) := by
  have aux_sym_5952 : Matrix.J (Fin g) ℝ = aux_sym_4062 (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [aux_sym_4062, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [aux_sym_6869, Matrix.map_sub _ (map_sub l), aux_sym_5952, eq_of_matrix_lem_72, eq_of_matrix_lem_72, show (aux_sym_4062 b)ᵀ = aux_sym_4062 bᵀ from rfl, ← aux_eq_lem_15563, eq_of_matrix_lem_744]
  rfl
theorem aux_lem_19593 {R : Type} [Field R] (x y : aux_sym_8656 g r R) : (aux_sym_6869 x y)ᵀ = aux_sym_6869 x y := by
  simp only [aux_sym_6869, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem aux_lem_17991 : auxDef_4088 := by
  intro mean aux_sym_8575 aux_sym_816 aux_sym_509 aux_sym_5811 G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => mem_of_matrix_lem_39 (W.mem γ)
  let N : Submodule ℝ (AuxNs4330 r ℝ) := Submodule.span ℝ {A | (∃ x ∈ aux_sym_9204 ℝ B, ∃ x' ∈ aux_sym_9204 ℝ B, A = aux_sym_6869 x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • aux_sym_6869 (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ aux_sym_9204 ℝ B, ∀ x' ∈ aux_sym_9204 ℝ B, aux_sym_6869 x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have aux_sym_6544 : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • aux_sym_6869 (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have h_step_43888 : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact aux_lem_19593 x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (aux_lem_19593 _ _) _)
  have aux_sym_1186 : ∀ γ, aux_sym_4062 (X.c γ) + aux_sym_6869 (aux_sym_4062 (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (auxDef_2809 γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • aux_sym_6869 (X.v (auxDef_2809 γ.1 p0.2.1) - _) y ∈ N :=
      (aux_sym_6544 _ (hc.aux_sym_940 γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := mem_of_submodule_lem_110 W.aux_sym_472 γ _ (W.pt p0 hp0).1
    have h5 : aux_sym_6869 (aux_sym_2041 ℝ (X.π γ) * X.v p0.2.1) y = aux_sym_6869 (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, aux_eq_lem_9207]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [aux_eq_lem_16168, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : AuxNs4330 r ℝ →ₗ[ℝ] ℝ) (μ : aux_sym_8656 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (aux_sym_4062 (aux_sym_6869 x x')) = 0) →
      (∀ γ, l (aux_sym_4062 (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := matrix_linear_map_eq_lem_4 μ
    have h3 : ∀ x ∈ aux_sym_9204 ℝ B, ∀ x' ∈ aux_sym_9204 ℝ B, l (aux_sym_6869 x x') = 0 := fun x hx =>
      of_matrix_submodule_lem_3 ⊥ (l ∘ₗ matrixLinearMapDef_5 ℝ x) fun x' hx' => of_matrix_submodule_lem_3 ⊥ (l ∘ₗ (matrixLinearMapDef_5 ℝ).flip (aux_sym_4062 x'))
        (fun z hz => (congrArg l (aux_eq_lem_13702 z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := aux_sym_5811 G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (matrixLinearMapDef_5 ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (aux_sym_816 _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (aux_sym_4062 (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (matrixLinearMapDef_5 ℝ).flip y).restrictScalars ℚ ∘ₗ matrixLinearMapDef _ _))
    (fun x hx x' hx' => (trace_eq_of_matrix_lem_8 l μ _).trans (by
      rw [aux_eq_lem_13702, hμ _ (n1 _ (mem_of_matrix_lem_39 hx) _ (mem_of_matrix_lem_39 hx')), map_zero, Rat.cast_zero]))
    fun γ => (trace_eq_of_matrix_lem_8 l μ _).trans (congrArg _ (by
      have := hμ _ (aux_sym_1186 γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨aux_sym_7933, h_step_17229⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have aux_sym_2439 : ∀ A : AuxNs4330 r ℚ, (aux_sym_4062 A).map aux_sym_7933 = A := fun A => by
    ext i j
    have := aux_eq_lem_5611 aux_sym_7933 (A i j) 1
    rwa [mul_one, h_step_17229, mul_one] at this
  have hmem : ∀ A ∈ N, A.map aux_sym_7933 ∈ L := fun A hA => ((aux_sym_816 _ _).1 L A).1 (hL ▸ hA) aux_sym_7933
  have aux_sym_2720 : ∀ γ : aux_sym_5458 g, aux_sym_4062 (aux_sym_2041 ℚ γ) = aux_sym_2041 ℝ γ := fun γ => by
    ext i j
    simp [aux_sym_4062, aux_sym_2041]
  have aux_sym_6589 : ∀ γ, aux_sym_2041 ℚ (X.π γ) * y.map aux_sym_7933 = y.map aux_sym_7933 := fun γ => by rw [← eq_of_matrix_lem_744, aux_sym_2720, W.inv]
  have aux_sym_9071 : ∀ γ, X.c γ + aux_sym_6869 (X.b γ) (y.map aux_sym_7933) ∈ L := fun γ => by
    have := hmem _ (aux_sym_1186 γ)
    rwa [Matrix.map_add _ (map_add aux_sym_7933), aux_sym_2439, eq_of_linear_map_lem_85] at this
  generalize y.map aux_sym_7933 = v₁ at aux_sym_6589 aux_sym_9071
  have aux_sym_9878 : ∀ x ∈ aux_sym_9204 ℝ B, aux_sym_6869 x (y - aux_sym_4062 v₁) ∈ N := fun x hx => mem_of_submodule_linear_map_lem_11 N _ fun l hl =>
    eq_zero_of_submodule_linear_map_lem_2 W.aux_sym_6447 (l ∘ₗ (matrixLinearMapDef_5 ℝ).flip (y - aux_sym_4062 v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (aux_sym_1186 γ) (hL ▸ mem_of_matrix_lem_39 (aux_sym_9071 γ)))
      rw [eq_of_matrix_lem_295, aux_eq_lem_13702, add_sub_add_left_eq_sub, aux_eq_lem_16168, aux_eq_lem_16168, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, aux_sym_9222⟩ := aux_sym_509 G g r d e h S Γ hc hconn X v₁
  have h_step_3313 : Y.π = X.π := congrArg AuxStruct325.π t1
  have aux_sym_2 : Y.pr = X.pr := congrArg AuxStruct325.pr t1
  have aux_sym_8738 : Y.b = X.b := funext fun γ => by rw [(aux_sym_9222 γ).1, aux_sym_6589, add_sub_cancel_right]
  have aux_sym_4538 : ∀ γ, Y.c γ = X.c γ + aux_sym_6869 (X.b γ) v₁ := fun γ => by
    have h1 : aux_sym_6869 v₁ (X.b γ + v₁) = -aux_sym_6869 (X.b γ) v₁ := by
      rw [aux_eq_lem_16168, map_add, ← aux_eq_lem_16168, ← aux_eq_lem_16168, aux_eq_lem_1383 v₁ (X.b γ), show aux_sym_6869 v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(aux_sym_9222 γ).2, aux_sym_6589, h1]
    module
  have h_step_37899 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ aux_sym_9204 ℝ B := fun p hp q hq => by
    have := (aux_sym_9204 ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have aux_sym_4074 := (aux_sym_8575 G d e h S Γ hc hconn g X.toAuxStruct325).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, aux_sym_9222⟩, ⟨by rw [h_step_3313, aux_sym_2]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.aux_sym_7843, mean G d e h S Γ hc hconn g Y.toAuxStruct325, h_step_3313 ▸ W.aux_sym_472,
    fun γ => ⟨aux_sym_8738 ▸ W.mem γ, aux_sym_4538 γ ▸ aux_sym_9071 γ⟩, by rw [h_step_3313, aux_sym_8738]; exact W.aux_sym_6447, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨aux_sym_2 ▸ (W.pt p hp).2 _ (mem_of_matrix_lem_39 hx), ?_⟩, fun a ha => ?_⟩⟩, aux_sym_6589⟩
  · have := congrArg (fun Z => Z.map aux_sym_7933) (h_step_43888 _ (hL ▸ mem_of_matrix_lem_39 hA))
    exact (aux_sym_2439 Aᵀ).symm.trans (this.trans (aux_sym_2439 A))
  · obtain ⟨s, t, rfl, -⟩ := aux_sym_4074 a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.aux_sym_472 γ x hx) hx)
  · have := hmem _ (n1 _ (mem_of_matrix_lem_39 hx) _ (mem_of_matrix_lem_39 hx'))
    rwa [← aux_eq_lem_13702, aux_sym_2439] at this
  · obtain ⟨l', hl'⟩ := matrix_linear_map_eq_lem_4 l
    have := key l' (-μ - l ∘ₗ (matrixLinearMapDef_5 ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [aux_sym_4538, aux_sym_8738, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (aux_sym_6869 _ _) by linarith)) _ (hL ▸ mem_of_matrix_lem_39 hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨h_step_37899 p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (aux_sym_6544 p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (aux_sym_9878 _ (h_step_37899 p hp q hq)))), (aux_sym_6544 p hp q hq).1⟩
    rw [aux_eq_lem_1383 (aux_sym_4062 v₁), aux_eq_lem_1383 (aux_sym_4062 v₁)]
    simp only [aux_eq_lem_16168, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, aux_eq_lem_1383, ← sub_add_sub_cancel _ y, aux_eq_lem_16168, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (mem_of_matrix_lem_39 hx) _ (W.pt p hp).1) (aux_sym_9878 _ (mem_of_matrix_lem_39 hx)))
  · obtain ⟨s, t, rfl, -⟩ := aux_sym_4074 a ha
    rw [(t2 _).1, show toR _ = matrixLinearMapDef _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (aux_sym_9204 ℝ B).sub_mem (mem_of_submodule_lem_110 W.aux_sym_472 γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show matrixLinearMapDef _ _ _ = aux_sym_4062 _ from rfl, eq_of_matrix_lem_110, eq_of_matrix_lem_375, ← aux_eq_lem_12577 ℚ, aux_sym_2720, aux_sym_2720, aux_eq_lem_12577, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← aux_eq_lem_10743, aux_sym_6589, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end aux_sym_2832.aux_sym_5475
