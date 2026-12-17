module
public import Proofs.Matrix.MatrixComplex12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem eq_of_complex_lem_126 (t : auxDef_8359 g → ℂ) : matrixComplexDef_112 (matrixComplexSumDef_14 t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | aux_sym_8036
  · simp only [matrixComplexDef_112, le_of_complex_lem_50, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => aux_sym_8036 (le_antisymm hij h)
    simp [matrixComplexDef_112, le_of_complex_lem_50, hij, hji, aux_sym_8036]

private theorem eq_of_complex_lem_734 (x y : optionDef_95 g → ℂ) : matrixDef_67 (x + y) = matrixDef_67 x + matrixDef_67 y := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem eq_of_complex_lem_801 (c : ℂ) (x : optionDef_95 g → ℂ) : matrixDef_67 (c • x) = c • matrixDef_67 x := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem eq_of_matrix_complex_lem_254 (A B : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_112 (A + B) = matrixComplexDef_112 A + matrixComplexDef_112 B := by
  funext p
  simp only [matrixComplexDef_112, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem eq_of_matrix_complex_lem_124 (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_112 (c • A) = c • matrixComplexDef_112 A := by
  funext p
  simp only [matrixComplexDef_112, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem of_matrix_complex_lem_111 (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def matrixLinearMapRingHomDef_8 (V : Matrix (Fin g) (Fin g) ℂ) : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ where
  toFun := matrixComplexDef_155 (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [matrixComplexDef_155]
    | some p =>
      simp only [matrixComplexDef_155, Option.elim_some, Pi.add_apply, eq_of_complex_lem_734, Matrix.mul_add, Matrix.add_mul,
        eq_of_matrix_complex_lem_254]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [matrixComplexDef_155, mul_assoc]
    | some p =>
      simp only [matrixComplexDef_155, Option.elim_some, Pi.smul_apply, eq_of_complex_lem_801, Matrix.mul_smul, Matrix.smul_mul,
        eq_of_matrix_complex_lem_124, RingHom.id_apply]

private theorem linear_map_eq_of_matrix_complex_lem {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (matrixLinearMapRingHomDef_8 V).comp (matrixLinearMapRingHomDef_8 W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [matrixLinearMapRingHomDef_8, matrixComplexDef_155]
  | some p =>
    change matrixComplexDef_112 (Vᵀ * matrixDef_67 (matrixComplexDef_155 (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [eq_of_matrix_complex_lem_218 (fun τ hτ => of_matrix_complex_lem_111 W hτ)]
    have hc : Vᵀ * (Wᵀ * matrixDef_67 x * W) * V = (W * V)ᵀ * matrixDef_67 x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, matrixDef_67, eq_of_complex_lem_126]

private theorem eq_of_matrix_complex_lem_251 (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * matrixComplexDef_129 ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [matrixComplexDef_129, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem linear_map_complex_eq_of_matrix_lem (U : Matrix (Fin g) (Fin g) ℤ) (o q : optionDef_95 g) :
    ∃ n : ℤ, LinearMap.toMatrix' (matrixLinearMapRingHomDef_8 (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : matrixDef_67 (Pi.single (none : optionDef_95 g) (1 : ℂ)) = 0 := by
      simp [matrixDef_67, matrixComplexSumDef_14]
    cases o with
    | none => exact ⟨1, by simp [matrixLinearMapRingHomDef_8, matrixComplexDef_155]⟩
    | some p => exact ⟨0, by simp [matrixLinearMapRingHomDef_8, matrixComplexDef_155, hB, matrixComplexDef_112]⟩
  | some q =>
    have hB : matrixDef_67 (Pi.single (some q) (1 : ℂ)) = matrixComplexDef_129 q := by
      simp [matrixDef_67, matrixComplexSumDef_14, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [matrixLinearMapRingHomDef_8, matrixComplexDef_155]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have aux_sym_6589 : matrixLinearMapRingHomDef_8 (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          matrixComplexDef_112 ((U.map ((↑) : ℤ → ℂ))ᵀ * matrixComplexDef_129 ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change matrixComplexDef_112 (_ * matrixDef_67 (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [aux_sym_6589]
      simp only [matrixComplexDef_112]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [eq_of_matrix_complex_lem_251 _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [eq_of_matrix_complex_lem_251 _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem det_linear_map_eq_of_matrix_lem (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (matrixLinearMapRingHomDef_8 (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using linear_map_complex_eq_of_matrix_lem U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (matrixLinearMapRingHomDef_8 (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem linear_map_eq_of_matrix_complex_lem_2 (V : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_155 (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (matrixLinearMapRingHomDef_8 V)) :=
  rfl

theorem complex_of_matrix_lem_6 (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [linear_map_eq_of_matrix_complex_lem_2]
  exact ContinuousLinearMap.contDiff _

theorem det_linear_map_eq_of_matrix_lem_4 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : optionDef_95 g → ℂ) :
    LinearMap.det (fderiv ℂ (matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (matrixComplexDef_155 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) = -1 := by
  rw [linear_map_eq_of_matrix_complex_lem_2, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := det_linear_map_eq_of_matrix_lem U
  obtain ⟨m, hm⟩ := det_linear_map_eq_of_matrix_lem U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, linear_map_eq_of_matrix_complex_lem hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end aux_sym_5167.aux_sym_6953
