import Proofs.Matrix.MatrixDefs
import Proofs.NumberField.NumberFieldMatrixDet15

namespace AuxNs4304

open Matrix AuxNs4254

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

private theorem iff_of_matrix_lem_9 {x : Matrix κ κ ℤ} :
    x ∈ matrixSubringComapDef j ↔ j * x.map ((↑) : ℤ → ℝ) = x.map ((↑) : ℤ → ℝ) * j := by
  simp [matrixSubringComapDef, Subring.mem_centralizer_iff]

omit [DecidableEq κ] in
private theorem aux_eq_lem_2662 (x y : Matrix κ κ ℤ) :
    (x * y).map ((↑) : ℤ → ℝ) = x.map (↑) * y.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem AuxNs186.aux_sym_3752 (h : AuxNs186 j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) = -(E.map ((↑) : ℤ → ℝ) * j) := by
  have h1 : (jᵀ * E.map ((↑) : ℤ → ℝ))ᵀ = jᵀ * E.map ((↑) : ℤ → ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.positive.1
  have h2 : (E.map ((↑) : ℤ → ℝ))ᵀ = -E.map ((↑) : ℤ → ℝ) := by
    rw [← transpose_map, h.alternating]
    ext a b
    simp
  rw [← h1, transpose_mul, transpose_transpose, h2, Matrix.neg_mul]

omit [DecidableEq κ] in
private theorem eq_of_matrix_lem_124 {x s : Matrix κ κ ℤ} (hs : E * s = xᵀ * E) :
    E.map ((↑) : ℤ → ℝ) * s.map (↑) = (x.map ((↑) : ℤ → ℝ))ᵀ * E.map (↑) := by
  rw [← aux_eq_lem_2662, hs, aux_eq_lem_2662, transpose_map]

private theorem AuxNs186.aux_lem_29803 (h : AuxNs186 j E) (x : matrixSubringComapDef j) :
    ∃ s : matrixSubringComapDef j, E * s.1 = x.1ᵀ * E := by
  have hs : E * (E⁻¹ * (x.1ᵀ * E)) = x.1ᵀ * E := mul_nonsing_inv_cancel_left _ _ h.fld_1968
  refine ⟨⟨_, iff_of_matrix_lem_9.2 ?_⟩, hs⟩
  have hE : IsUnit (E.map ((↑) : ℤ → ℝ)) :=
    ((isUnit_iff_isUnit_det E).2 h.fld_1968).map (Int.castRingHom ℝ).mapMatrix
  have h1 := eq_of_matrix_lem_124 hs
  have h2 := congrArg transpose (iff_of_matrix_lem_9.1 x.2)
  have h3 : E.map ((↑) : ℤ → ℝ) * j = -(jᵀ * E.map (↑)) := by rw [h.aux_sym_3752, neg_neg]
  rw [transpose_mul, transpose_mul] at h2
  refine hE.mul_left_cancel ?_
  generalize (E⁻¹ * (x.1ᵀ * E)).map ((↑) : ℤ → ℝ) = S at h1 ⊢
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ _ j, h3, Matrix.neg_mul, Matrix.mul_assoc, h1,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]

theorem AuxNs186.aux_eq_lem_2133 (h : AuxNs186 j E) :
    ∃ _ : StarRing (matrixSubringComapDef j), ∀ x : matrixSubringComapDef j, E * (star x).1 = x.1ᵀ * E := by
  have hE : IsUnit E := (isUnit_iff_isUnit_det E).2 h.fld_1968
  choose s hs using h.aux_lem_29803
  have ext : ∀ x y : matrixSubringComapDef j, E * x.1 = E * y.1 → x = y := fun x y e => Subtype.ext (hE.mul_left_cancel e)
  refine ⟨{ star := s, star_involutive := fun x => ext _ _ ?_, star_mul := fun x y => ext _ _ ?_,
            star_add := fun x y => ext _ _ ?_ }, hs⟩
  · have e := congrArg transpose (hs x)
    rw [transpose_mul, transpose_mul, transpose_transpose, h.alternating, Matrix.mul_neg, Matrix.neg_mul,
      neg_inj] at e
    exact (hs _).trans e
  · change E * (s (x * y)).1 = E * ((s y).1 * (s x).1)
    rw [hs, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, Subring.coe_mul]
  · change E * (s (x + y)).1 = E * ((s x).1 + (s y).1)
    rw [hs, Matrix.mul_add, hs, hs, ← Matrix.add_mul, ← transpose_add, Subring.coe_add]

omit [DecidableEq κ] in
private theorem trace_sum_eq_of_matrix_lem_4 (A : Matrix κ κ ℝ) : (Aᵀ * A).trace = ∑ b, ∑ a, A a b ^ 2 := by
  simp [trace, Matrix.mul_apply, sq]

omit [DecidableEq κ] in
private theorem trace_le_of_matrix_lem (A B : Matrix κ κ ℝ) :
    ((A * B)ᵀ * (A * B)).trace ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
  rw [trace_sum_eq_of_matrix_lem_4, trace_sum_eq_of_matrix_lem_4, trace_sum_eq_of_matrix_lem_4, Finset.sum_comm (f := fun b a =>
    A a b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
private theorem AuxNs186.aux_lem_5303 (h : AuxNs186 j E) [StarRing (matrixSubringComapDef j)]
    (hs : ∀ x : matrixSubringComapDef j, E * (star x).1 = x.1ᵀ * E) :
    ∃ φ : matrixSubringComapDef j →+* Matrix κ κ ℝ, Function.Injective φ ∧
      ∀ x, (((star x * x).1.trace : ℤ) : ℝ) = ((φ x)ᵀ * φ x).trace := by
  obtain ⟨C, ⟨C, rfl⟩, hC⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hC
  let ψ : matrixSubringComapDef j →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix.comp (matrixSubringComapDef j).subtype
  let φ : matrixSubringComapDef j →+* Matrix κ κ ℝ := (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct C)).comp ψ
  have hφ : ∀ x, φ x = C.1 * x.1.map ((↑) : ℤ → ℝ) * (C⁻¹).1 := fun x => rfl
  have aux_sym_6778 : ∀ x, (φ x).trace = ((x.1.trace : ℤ) : ℝ) := fun x => by
    rw [hφ, trace_units_conj]
    simp [trace]
  have h_step_14244 : ∀ x, φ (star x) = (φ x)ᵀ := fun x => by
    have h1 : C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ) = (x.1.map ((↑) : ℤ → ℝ))ᵀ * (C.1ᵀ * C.1) := by
      rw [← hC, h.aux_sym_3752, Matrix.neg_mul, Matrix.mul_assoc, iff_of_matrix_lem_9.1 (star x).2, ← Matrix.mul_assoc,
        eq_of_matrix_lem_124 (hs x), Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : (C⁻¹).1ᵀ * C.1ᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    rw [hφ, hφ, transpose_mul, transpose_mul, ← Matrix.one_mul (C.1 * _ * _), ← h2]
    calc _ = (C⁻¹).1ᵀ * (C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ)) * (C⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine ⟨φ, fun x y e => ?_, fun x => by rw [← h_step_14244, ← map_mul, aux_sym_6778]⟩
  rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at e
  exact Subtype.ext (Matrix.map_injective Int.cast_injective e)

theorem AuxNs186.aux_lem_21509 (h : AuxNs186 j E) [StarRing (matrixSubringComapDef j)]
    (hs : ∀ x : matrixSubringComapDef j, E * (star x).1 = x.1ᵀ * E) :
    AuxNs3619 ((traceAddMonoidHom κ ℤ).comp (matrixSubringComapDef j).subtype.toAddMonoidHom) := by
  obtain ⟨φ, hφ, hτ⟩ := h.aux_lem_5303 hs
  refine ⟨fun x y => trace_mul_comm x.1 y.1, fun x hx => ?_, fun x y => ?_⟩
  · have h0 : φ x ≠ 0 := fun e => hx (hφ (e.trans (map_zero φ).symm))
    have h1 : 0 ≤ ((φ x)ᵀ * φ x).trace := by
      rw [trace_sum_eq_of_matrix_lem_4]
      positivity
    have h2 : ((φ x)ᵀ * φ x).trace ≠ 0 := fun e => h0 (by
      rwa [← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff] at e)
    have h3 := h1.lt_of_ne' h2
    rw [← hτ] at h3
    exact_mod_cast h3
  · have h3 := trace_le_of_matrix_lem (φ x) (φ y)
    rw [← map_mul, ← hτ, ← hτ, ← hτ] at h3
    exact_mod_cast h3

end AuxNs4304
