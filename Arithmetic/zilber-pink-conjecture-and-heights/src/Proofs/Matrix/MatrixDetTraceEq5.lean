import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
import Proofs.Matrix.MatrixTraceSubmoduleDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace AuxNs1214
variable {g : ℕ}

open scoped MatrixOrder in
theorem aux_lem_159 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_7875 (A B : AuxNs196 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem aux_eq_lem_1742 (A B : AuxNs196 g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem aux_eq_lem_5416 (a : ℚ) (A : AuxNs196 g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem aux_eq_zero_lem_1625 : toR (0 : AuxNs196 g ℚ) = 0 := by ext i j; simp [toR]
theorem aux_eq_lem_8692 (A : AuxNs196 g ℤ) : toR (aux_sym_345 A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, aux_sym_345]
theorem trace_eq_lem_32 (A : AuxNs196 g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem aux_sym_7332 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : toR A ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem le_of_submodule_lem_44 {𝔩 : Lie g} (W : Submodule ℝ (AuxNs196 g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : aux_sym_4713 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem aux_lem_9645 {𝔩 : Lie g} (h : auxDef_7669 𝔩) : ∀ Y ∈ aux_sym_4713 𝔩, aux_sym_2941 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have aux_sym_5952 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [aux_eq_lem_1742, aux_eq_lem_4133, aux_eq_lem_4133, aux_sym_5952, aux_eq_zero_lem_1625] at h1
    exact h1
  | zero => simp [aux_sym_2941]
  | add x y _ _ hx hy =>
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold aux_sym_2941 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem aux_mem_lem_1350 {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ aux_sym_4713 𝔥, ∀ z ∈ aux_sym_4713 𝔫, a * z - z * a ∈ aux_sym_4713 𝔫 := by
  intro a ha z hz
  refine le_of_submodule_lem_44 ((aux_sym_4713 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine le_of_submodule_lem_44 ((aux_sym_4713 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ aux_sym_4713 𝔫
  rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, ← aux_eq_lem_7875]
  exact aux_sym_7332 ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem trace_eq_zero_of_submodule_lem {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : AuxNs196 g ℝ)
    (hy : ∀ z ∈ aux_sym_4713 𝔫, ∀ z' ∈ aux_sym_4713 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ aux_sym_4713 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine le_of_submodule_lem_44 (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [aux_eq_lem_7875, aux_eq_lem_4133, aux_eq_lem_4133]
    exact hy _ (aux_sym_7332 hA) _ (aux_sym_7332 hB)
  | zero => rw [aux_eq_zero_lem_1625, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [aux_eq_lem_1742, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [aux_eq_lem_5416, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end AuxNs1214

open AuxNs1214 in
theorem aux_lem_3609 (h1 : AuxNs382) (h3 : aux_sym_6390) (h5 : aux_sym_3740) : auxDef_9569 := by
  intro g
  refine ⟨(8 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 4) * Fintype.card (aux_sym_6975 g × aux_sym_6975 g), ?_⟩
  intro 𝔥 𝔫 τ N h_step_39911 h_step_32601 hle aux_sym_8526 h_step_31583 hN
  obtain ⟨hcc, -, hQ, aux_sym_6395, -⟩ := (h1 g).1 τ h_step_39911.1
  obtain ⟨P, hP⟩ := aux_lem_159 _ hQ
  have h_step_28935 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at aux_sym_6395
    exact IsUnit.of_mul_eq_one_right _ aux_sym_6395
  obtain ⟨st, b, I, hst⟩ := aux_lem_182 P P⁻¹ (Matrix.mul_nonsing_inv P h_step_28935) (Matrix.nonsing_inv_mul P h_step_28935)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, aux_sym_5787 𝔩 τ → ∀ x ∈ aux_sym_4713 𝔩, st x ∈ aux_sym_4713 𝔩 := by
    intro 𝔩 h_step_13154 x hx
    have aux_sym_2720 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (aux_lem_9645 h_step_13154.2.1 x hx)
    have e : aux_sym_9137 τ * st x = aux_sym_9137 τ * (aux_sym_822 τ * x * aux_sym_822 τ) := by
      rw [hst, aux_sym_9137, Matrix.mul_neg, ← Matrix.mul_assoc, aux_sym_2720, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (aux_sym_822 τ) x, Matrix.mul_assoc _ (aux_sym_822 τ), ← Matrix.mul_assoc (aux_sym_822 τ) (aux_sym_822 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_step_13154).1 x hx
  obtain ⟨-, -, -, aux_sym_6589, -, hpr⟩ := h5 g 𝔥 τ h_step_39911
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_step_39449⟩ := h5 g 𝔫 τ h_step_32601
  obtain ⟨v, aux_sym_6589⟩ := (aux_sym_6589 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, aux_sym_7858, -⟩ := hpr N v aux_sym_6589
  obtain ⟨p1, p2, aux_sym_838, -⟩ := h_step_39449 N₀ v₀ hv₀
  have he : aux_sym_7730 (aux_sym_4713 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, aux_sym_7858⟩
  have hp₀ : aux_sym_7730 (aux_sym_4713 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, aux_sym_838⟩
  have aux_sym_6804 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : aux_sym_7730 (aux_sym_4713 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [aux_eq_lem_1749]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [aux_eq_lem_1749, hp₀.id x hx, smul_smul, inv_mul_cancel₀ aux_sym_6804]
    · rw [aux_eq_lem_1749, aux_eq_lem_1749, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_step_19628, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_step_39911) (hstab 𝔫 h_step_32601)
    (le_of_submodule_lem_44 _ fun A hA => aux_sym_7332 (hle hA)) (aux_mem_lem_1350 aux_sym_8526) (trace_eq_zero_of_submodule_lem h_step_31583)
  refine ⟨D, h_step_19628.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, aux_sym_4104⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [aux_eq_lem_8692]), fun Y hY => ?_⟩
  have h := aux_sym_4104 _ (aux_sym_7332 hY)
  rw [← aux_eq_lem_8692, ← aux_eq_lem_8692, ← Rat.cast_natCast, ← aux_eq_lem_5416, ← aux_eq_lem_7875, ← aux_eq_lem_4133, trace_eq_lem_32] at h
  exact_mod_cast h

end aux_sym_9078
