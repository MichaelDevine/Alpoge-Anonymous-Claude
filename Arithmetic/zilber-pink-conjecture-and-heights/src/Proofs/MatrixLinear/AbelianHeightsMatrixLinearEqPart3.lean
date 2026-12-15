module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem matrix_linear_eq_lem_1552 (t : matrixDef_580 g → ℂ) : matrixMatrixDef_178 (IsMatrixSumLePred2 t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | coeff_ne_zero_of_val_lem
  · simp only [matrixMatrixDef_178, matrix_linear_le_lem_1050, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => coeff_ne_zero_of_val_lem (le_antisymm hij h)
    simp [matrixMatrixDef_178, matrix_linear_le_lem_1050, hij, hji, coeff_ne_zero_of_val_lem]

private theorem matrix_linear_eq_lem_9364 (x y : matrixDef_596 g → ℂ) : matrixDef_182 (x + y) = matrixDef_182 x + matrixDef_182 y := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrix_eq_lem_2234 (c : ℂ) (x : matrixDef_596 g → ℂ) : matrixDef_182 (c • x) = c • matrixDef_182 x := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem matrix_linear_eq_of_matrix_lem_1192 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_178 (A + B) = matrixMatrixDef_178 A + matrixMatrixDef_178 B := by
  funext p
  simp only [matrixMatrixDef_178, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem matrix_linear_eq_of_matrix_lem_572 (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_178 (c • A) = c • matrixMatrixDef_178 A := by
  funext p
  simp only [matrixMatrixDef_178, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem matrix_linear_prop_of_matrix_lem_252 (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def matrixDef_454 (V : Matrix (Fin g) (Fin g) ℂ) : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ where
  toFun := matrixDef_718 (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [matrixDef_718]
    | some p =>
      simp only [matrixDef_718, Option.elim_some, Pi.add_apply, matrix_linear_eq_lem_9364, Matrix.mul_add, Matrix.add_mul,
        matrix_linear_eq_of_matrix_lem_1192]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [matrixDef_718, mul_assoc]
    | some p =>
      simp only [matrixDef_718, Option.elim_some, Pi.smul_apply, matrix_eq_lem_2234, Matrix.mul_smul, Matrix.smul_mul,
        matrix_linear_eq_of_matrix_lem_572, RingHom.id_apply]

private theorem matrix_linear_eq_of_matrix_lem_1220 {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (matrixDef_454 V).comp (matrixDef_454 W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [matrixDef_454, matrixDef_718]
  | some p =>
    change matrixMatrixDef_178 (Vᵀ * matrixDef_182 (matrixDef_718 (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [core_arithmetic_eq_of_matrix_lem_644 (fun τ hτ => matrix_linear_prop_of_matrix_lem_252 W hτ)]
    have hc : Vᵀ * (Wᵀ * matrixDef_182 x * W) * V = (W * V)ᵀ * matrixDef_182 x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matrixDef_182, matrix_linear_eq_lem_1552]

private theorem matrix_linear_eq_of_matrix_lem_1174 (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * matrixDef_632 ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [matrixDef_632, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem matrix_eq_lem_1384 (U : Matrix (Fin g) (Fin g) ℤ) (o q : matrixDef_596 g) :
    ∃ n : ℤ, LinearMap.toMatrix' (matrixDef_454 (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : matrixDef_182 (Pi.single (none : matrixDef_596 g) (1 : ℂ)) = 0 := by
      simp [matrixDef_182, IsMatrixSumLePred2]
    cases o with
    | none => exact ⟨1, by simp [matrixDef_454, matrixDef_718]⟩
    | some p => exact ⟨0, by simp [matrixDef_454, matrixDef_718, hB, matrixMatrixDef_178]⟩
  | some q =>
    have hB : matrixDef_182 (Pi.single (some q) (1 : ℂ)) = matrixDef_632 q := by
      simp [matrixDef_182, IsMatrixSumLePred2, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [matrixDef_454, matrixDef_718]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have core_arithmetic_eq_lem_15176 : matrixDef_454 (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          matrixMatrixDef_178 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixDef_632 ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change matrixMatrixDef_178 (_ * matrixDef_182 (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [core_arithmetic_eq_lem_15176]
      simp only [matrixMatrixDef_178]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [matrix_linear_eq_of_matrix_lem_1174 _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [matrix_linear_eq_of_matrix_lem_1174 _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem det_eq_of_matrix_lem (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (matrixDef_454 (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using matrix_eq_lem_1384 U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (matrixDef_454 (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem cont_eq_of_matrix_lem_10 (V : Matrix (Fin g) (Fin g) ℂ) :
    matrixDef_718 (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (matrixDef_454 V)) :=
  rfl

theorem matrix_linear_eq_of_matrix_lem_120 (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [cont_eq_of_matrix_lem_10]
  exact ContinuousLinearMap.contDiff _

theorem det_deriv_eq_of_matrix_lem_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : matrixDef_596 g → ℂ) :
    LinearMap.det (fderiv ℂ (matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (matrixDef_718 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) = -1 := by
  rw [cont_eq_of_matrix_lem_10, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := det_eq_of_matrix_lem U
  obtain ⟨m, hm⟩ := det_eq_of_matrix_lem U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, matrix_linear_eq_of_matrix_lem_1220 hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end Arithmetic2.AbelianHeights
