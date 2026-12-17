import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

private lemma eq_of_linear_map_lem {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : AuxNs196 g ℝ) (N : AuxNs196 g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma eq_of_linear_map_lem_26 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : AuxNs196 g ℚ) (M : AuxNs196 g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma eq_of_linear_map_lem_20 {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : AuxNs196 g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma aux_eq_lem_9433 {g : ℕ} (γ : aux_sym_5458 g) :
    aux_sym_2041 ℝ γ = (aux_sym_2041 ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [aux_sym_2041]

private lemma aux_eq_lem_15583 {g : ℕ} (γ : aux_sym_5458 g) (b : AuxNs196 g ℚ) :
    auxDef_13176 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (auxDef_13176 ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : AuxNs196 g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [auxDef_13176, auxDef_13176, aux_eq_lem_9433, aux_eq_lem_9433, h, h]

private lemma aux_lem_9472 {g : ℕ} (γ : aux_sym_5458 g) (b : AuxNs196 g ℚ) :
    auxDef_13176 ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (auxDef_13176 ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [aux_eq_lem_15583]
  ext i j
  simp

private lemma aux_eq_lem_7812 {g : ℕ} (R : Type) [CommRing R] (γ : aux_sym_5458 g) : auxDef_13176 R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [auxDef_13176, Matrix.mul_one, aux_sym_2041, aux_sym_2041, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma matrix_eq_lem_33 (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem aux_lem_14269 : auxDef_5172 := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : AuxNs196 g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, aux_eq_lem_7812] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : AuxNs196 g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (auxDef_13176 ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : AuxNs196 g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [aux_lem_9472] at hb
    have aux_sym_5060 : ∀ M N : AuxNs196 g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have h_step_20756 : ∀ F : aux_sym_5458 g → AuxNs196 g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [aux_sym_5060, eq_of_linear_map_lem, eq_of_linear_map_lem_26, h_step_20756] at hb
    simp only [eq_of_linear_map_lem_20] at hb
    have aux_sym_8526 : ∀ M : AuxNs196 g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [aux_sym_8526] using hb
  ·
    unfold auxDef_7669 at ha ⊢
    have h0 := congrArg (fun M : AuxNs196 g ℝ => M.map l) ha
    rw [matrix_eq_lem_33] at h0
    have aux_sym_5060 : ∀ M N : AuxNs196 g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [aux_sym_5060, eq_of_linear_map_lem, eq_of_linear_map_lem_26, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end aux_sym_9078.aux_sym_5475
