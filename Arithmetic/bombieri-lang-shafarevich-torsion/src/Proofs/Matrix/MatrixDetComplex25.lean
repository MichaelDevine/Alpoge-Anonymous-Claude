import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ}

private def aux_sym_4433 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : aux_sym_3628 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma aux_eq_lem_13595 (τ : aux_sym_3628 g) (hτ : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, aux_sym_1184, h]
  · simp only [sym, aux_sym_1184, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma aux_eq_lem_569 (v : complexDef_360 g) : aux_sym_1184 (sym v) = v := by
  funext p
  simp [sym, aux_sym_1184, p.2]

private lemma aux_lem_21210 (v : complexDef_360 g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma complex_lem_136 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) :
    aux_sym_2041 ℂ γ * fromRows τ (1 : aux_sym_3628 g) = fromRows (aux_sym_4433 γ.1 τ) (den γ.1 τ) := by
  unfold aux_sym_2041
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, aux_sym_4433]

private lemma aux_eq_lem_16091 (γ : aux_sym_5458 g) :
    (aux_sym_2041 ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * aux_sym_2041 ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [aux_sym_2041] using h

private lemma matrix_complex_eq_lem_16 (X N : aux_sym_3628 g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma aux_eq_lem_2939 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * aux_sym_4433 γ.1 τ = (aux_sym_4433 γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := matrix_complex_eq_lem_16 (aux_sym_4433 γ.1 τ) (den γ.1 τ)
  rw [← complex_lem_136, transpose_mul] at e1
  set P := fromRows τ (1 : aux_sym_3628 g)
  set G := aux_sym_2041 ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, aux_eq_lem_16091, matrix_complex_eq_lem_16, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma of_det_lem_16 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (aux_sym_47 γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := aux_eq_lem_2939 γ τ hτ
  change (aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹
  calc (aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((aux_sym_4433 γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma complex_eq_of_det_lem_3 (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hN : (den γ.1 τ).det ≠ 0) :
    aux_sym_2041 ℂ γ * fromRows τ (1 : aux_sym_3628 g) = fromRows (aux_sym_47 γ.1 τ) (1 : aux_sym_3628 g) * den γ.1 τ := by
  rw [complex_lem_136, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (aux_sym_4433 γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma aux_eq_lem_3513 (γ' γ : aux_sym_5458 g) : aux_sym_2041 ℂ (γ' * γ) = aux_sym_2041 ℂ γ' * aux_sym_2041 ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma complex_of_det_lem_2 (γ' γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hN : (den γ.1 τ).det ≠ 0) :
    aux_sym_2041 ℂ (γ' * γ) * fromRows τ (1 : aux_sym_3628 g) =
      fromRows (aux_sym_4433 γ'.1 (aux_sym_47 γ.1 τ) * den γ.1 τ) (den γ'.1 (aux_sym_47 γ.1 τ) * den γ.1 τ) := by
  rw [aux_eq_lem_3513, Matrix.mul_assoc, complex_eq_of_det_lem_3 γ τ hN, ← Matrix.mul_assoc,
    complex_lem_136, fromRows_mul]

private lemma complex_lem_105 (s : Set (complexDef_360 g)) : matrixDef_329 ℂ (fun w : complexDef_360 g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma complex_lem_245 (hU : aux_sym_4540) (M K : aux_sym_3628 g) (s : Set (complexDef_360 g)) :
    matrixDef_329 ℂ (fun w : complexDef_360 g => M * sym w + K) s := by
  have hM : matrixDef_329 ℂ (fun _ : complexDef_360 g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (complexDef_360 g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (complex_lem_105 s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma complex_analytic_of_det_lem_4 (hU : aux_sym_4540) (γ : aux_sym_5458 g) (v : complexDef_360 g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (auxDef_2809 γ) v := by
  have hX := complex_lem_245 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := complex_lem_245 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (complexDef_360 g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (complexDef_360 g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem aux_lem_12646 : auxDef_9380 := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : aux_sym_47 (1 : aux_sym_5458 g).1 (sym v) = sym v := by
      have e : ((1 : aux_sym_5458 g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [aux_sym_47, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [auxDef_2809, h1, aux_eq_lem_569]
  have hsym : sym (auxDef_2809 γ v) = aux_sym_47 γ.1 (sym v) :=
    aux_eq_lem_13595 _ (of_det_lem_16 γ _ (aux_lem_21210 v) hN)
  refine ⟨complex_analytic_of_det_lem_4 hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact complex_eq_of_det_lem_3 γ (sym v) hN
  · have e := complex_of_det_lem_2 γ' γ (sym v) hN
    rw [complex_lem_136] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show aux_sym_1184 _ = aux_sym_1184 (aux_sym_47 γ'.1 (sym (auxDef_2809 γ v)))
    rw [hsym]
    congr 1
    change aux_sym_4433 (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      aux_sym_4433 γ'.1 (aux_sym_47 γ.1 (sym v)) * (den γ'.1 (aux_sym_47 γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end aux_sym_9078.aux_sym_5475
