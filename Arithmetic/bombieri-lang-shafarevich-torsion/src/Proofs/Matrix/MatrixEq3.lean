import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.aux_sym_22
open Matrix
open aux_sym_9078 (aux_sym_7418)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem aux_eq_lem_14325 (R : Type) [Ring R] : aux_sym_364 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem eq_of_matrix_lem_562 (R : Type) [Ring R] (a : Matrix ι ι ℤ) : aux_sym_364 R aᵀ = (aux_sym_364 R a)ᵀ := by
  ext; simp

theorem aux_lem_114 (R : Type) [Ring R] (γ : GL ι ℤ) : aux_sym_364 R γ.1 * aux_sym_364 R γ⁻¹.1 = 1 := by
  rw [← aux_sym_1428, Units.mul_inv, aux_eq_lem_14325]

theorem aux_eq_lem_5621 (R : Type) [Ring R] (γ : GL ι ℤ) : aux_sym_364 R γ⁻¹.1 * aux_sym_364 R γ.1 = 1 := by
  rw [← aux_sym_1428, Units.inv_mul, aux_eq_lem_14325]

theorem eq_of_matrix_lem_713 (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : aux_sym_364 R γ.1 * (aux_sym_364 R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, aux_lem_114, Matrix.one_mul]

theorem eq_of_matrix_lem_914 (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (aux_sym_364 R γ⁻¹.1)ᵀ * ((aux_sym_364 R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, aux_lem_114, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (aux_sym_364 ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (aux_sym_364 ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, aux_eq_lem_5621, one_mulVec] using this

def matrixDef_294 (L : aux_sym_10109 Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι aux_sym_6885 where
  toFun s := aux_sym_364 aux_sym_6885 γ⁻¹.1 * L.ρ s * aux_sym_364 aux_sym_6885 γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact aux_eq_lem_5621 aux_sym_6885 γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, eq_of_matrix_lem_713]

end aux_sym_9716.P.aux_sym_22

open Matrix aux_sym_9716.P.aux_sym_22 in
theorem aux_sym_9716.P.aux_sym_27 (aux_sym_3326 : aux_sym_9716.matrixCardDef_5) : aux_sym_9716.auxDef_12687 := by
  intro Γ ι _ _ _ L χ aux_sym_10215
  obtain ⟨E, hj, ⟨h_step_31211, hpd⟩, hinv⟩ := aux_sym_10215
  obtain ⟨γ, w, hw⟩ := aux_sym_3326 ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1)ᵀ * aux_sym_9716.aux_sym_364 ℝ (γ.1ᵀ * E * γ.1) =
      (aux_sym_9716.aux_sym_364 ℝ γ.1)ᵀ * (L.jᵀ * aux_sym_9716.aux_sym_364 ℝ E) * aux_sym_9716.aux_sym_364 ℝ γ.1 := by
    rw [aux_sym_9716.aux_sym_1428, aux_sym_9716.aux_sym_1428, eq_of_matrix_lem_562]
    simp only [transpose_mul, Matrix.mul_assoc, eq_of_matrix_lem_914]
  refine ⟨γ, ⟨aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1, matrixDef_294 L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show aux_sym_9716.aux_sym_364 ℝ γ.1 * (aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1) = L.j * aux_sym_9716.aux_sym_364 ℝ γ.1
    simp only [Matrix.mul_assoc, eq_of_matrix_lem_713]
  · show aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1 * (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1 * L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1) = L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1
    simp only [Matrix.mul_assoc, eq_of_matrix_lem_713]
  · show aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j = aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1 * aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, aux_lem_114, Matrix.mul_one]
  · show aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1 * L.ρ s = aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1 * L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1 * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1
    simp only [Matrix.mul_assoc, aux_lem_114, Matrix.mul_one]
  · show aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1 * (aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, eq_of_matrix_lem_713]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, aux_eq_lem_5621]
  · simp only [transpose_mul, transpose_transpose, h_step_31211, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1)ᵀ * aux_sym_9716.aux_sym_364 ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1 * L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1)ᵀ * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 (γ.1ᵀ * E * γ.1) *
        (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ⁻¹.1 * L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1) = χ s • aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 (γ.1ᵀ * E * γ.1)
    rw [aux_sym_9716.aux_sym_1428, aux_sym_9716.aux_sym_1428, eq_of_matrix_lem_562]
    simp only [transpose_mul, Matrix.mul_assoc, eq_of_matrix_lem_914, eq_of_matrix_lem_713]
    rw [show (L.ρ s)ᵀ * (aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 E * (L.ρ s * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1)) =
      ((L.ρ s)ᵀ * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 E * L.ρ s) * aux_sym_9716.aux_sym_364 aux_sym_9716.aux_sym_6885 γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show aux_sym_9078.aux_sym_7418 _ ((aux_sym_9716.aux_sym_364 ℝ γ⁻¹.1 * L.j * aux_sym_9716.aux_sym_364 ℝ γ.1)ᵀ * aux_sym_9716.aux_sym_364 ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
