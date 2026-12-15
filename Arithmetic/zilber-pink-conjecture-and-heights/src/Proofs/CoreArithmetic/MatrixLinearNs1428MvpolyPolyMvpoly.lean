import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private def mvpolyPolyMvpolyDef_170 (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

private lemma matrix_eq_lem_2478 (τ : ArtinGaloisNs1088 g) (hτ : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j
  by_cases h : i ≤ j
  · simp [sym, mvpolyPolySuppDef_10, h]
  · simp only [sym, mvpolyPolySuppDef_10, of_apply]
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (hτ.apply j i).symm

private lemma core_arithmetic_eq_lem_766 (v : complexAnalyticDef_90 g) : mvpolyPolySuppDef_10 (sym v) = v := by
  funext p
  simp [sym, mvpolyPolySuppDef_10, p.2]

private lemma abs_eq_lem_972 (v : complexAnalyticDef_90 g) : (sym v).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.mpr h]
  · rfl
  · simp [sym, h.le, not_le.mpr h]

private lemma matrix_linear_eq_lem_4532 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) :
    complexAnalyticDef_30 ℂ γ * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows (mvpolyPolyMvpolyDef_170 γ.1 τ) (den γ.1 τ) := by
  unfold complexAnalyticDef_30
  conv_lhs => rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows]
  simp [den, mvpolyPolyMvpolyDef_170]

private lemma matrix_eq_lem_2938 (γ : IsMultiplicativeSpectrumPoint g) :
    (complexAnalyticDef_30 ℂ γ)ᵀ * Matrix.J (Fin g) ℂ * complexAnalyticDef_30 ℂ γ = Matrix.J (Fin g) ℂ := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_J] at h
  simpa [complexAnalyticDef_30] using h

private lemma matrix_eq_lem_966 (X N : ArtinGaloisNs1088 g) :
    (fromRows X N)ᵀ * Matrix.J (Fin g) ℂ * fromRows X N = Nᵀ * X - Xᵀ * N := by
  rw [transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg, add_comm]

private lemma core_arithmetic_eq_lem_4332 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hτ : τ.IsSymm) :
    (den γ.1 τ)ᵀ * mvpolyPolyMvpolyDef_170 γ.1 τ = (mvpolyPolyMvpolyDef_170 γ.1 τ)ᵀ * den γ.1 τ := by
  have e1 := matrix_eq_lem_966 (mvpolyPolyMvpolyDef_170 γ.1 τ) (den γ.1 τ)
  rw [← matrix_linear_eq_lem_4532, transpose_mul] at e1
  set P := fromRows τ (1 : ArtinGaloisNs1088 g)
  set G := complexAnalyticDef_30 ℂ γ
  rw [← Matrix.mul_assoc (Pᵀ * Gᵀ * Matrix.J (Fin g) ℂ) G P, Matrix.mul_assoc Pᵀ Gᵀ,
    Matrix.mul_assoc Pᵀ (Gᵀ * Matrix.J (Fin g) ℂ) G, matrix_eq_lem_2938, matrix_eq_lem_966, hτ.eq] at e1
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at e1
  exact (sub_eq_zero.mp e1.symm)

private lemma core_arithmetic_prop_of_det_lem_4 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hτ : τ.IsSymm) (hN : (den γ.1 τ).det ≠ 0) :
    (arithmeticAction γ.1 τ).IsSymm := by
  have hu : IsUnit (den γ.1 τ).det := isUnit_iff_ne_zero.mpr hN
  have key := core_arithmetic_eq_lem_4332 γ τ hτ
  change (mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ = mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹
  calc (mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹)ᵀ
      = ((den γ.1 τ)⁻¹)ᵀ * ((mvpolyPolyMvpolyDef_170 γ.1 τ)ᵀ * den γ.1 τ) * (den γ.1 τ)⁻¹ := by
        rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (den γ.1 τ * (den γ.1 τ)⁻¹)ᵀ * mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [← key, transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹ := by
        rw [mul_nonsing_inv _ hu, transpose_one, Matrix.one_mul]

private lemma core_arithmetic_eq_of_det_lem_46 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hN : (den γ.1 τ).det ≠ 0) :
    complexAnalyticDef_30 ℂ γ * fromRows τ (1 : ArtinGaloisNs1088 g) = fromRows (arithmeticAction γ.1 τ) (1 : ArtinGaloisNs1088 g) * den γ.1 τ := by
  rw [matrix_linear_eq_lem_4532, fromRows_mul, Matrix.one_mul]
  change _ = fromRows (mvpolyPolyMvpolyDef_170 γ.1 τ * (den γ.1 τ)⁻¹ * den γ.1 τ) _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]

private lemma matrix_eq_lem_660 (γ' γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 ℂ (γ' * γ) = complexAnalyticDef_30 ℂ γ' * complexAnalyticDef_30 ℂ γ :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma core_arithmetic_eq_of_det_lem_20 (γ' γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) (hN : (den γ.1 τ).det ≠ 0) :
    complexAnalyticDef_30 ℂ (γ' * γ) * fromRows τ (1 : ArtinGaloisNs1088 g) =
      fromRows (mvpolyPolyMvpolyDef_170 γ'.1 (arithmeticAction γ.1 τ) * den γ.1 τ) (den γ'.1 (arithmeticAction γ.1 τ) * den γ.1 τ) := by
  rw [matrix_eq_lem_660, Matrix.mul_assoc, core_arithmetic_eq_of_det_lem_46 γ τ hN, ← Matrix.mul_assoc,
    matrix_linear_eq_lem_4532, fromRows_mul]

private lemma complex_analytic_eq_lem_256 (s : Set (complexAnalyticDef_90 g)) : IsAnalyticMatrixMatrixEqPred ℂ (fun w : complexAnalyticDef_90 g => sym w) s := by
  intro i j w _
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left_of_eq_true (eq_true h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) ⟨(i, j), h⟩).analyticAt w
  · simp only [sym, of_apply, dite_eq_right_of_eq_false (eq_false h)]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) ⟨(j, i), le_of_not_ge h⟩).analyticAt w

private lemma core_arithmetic_eq_lem_17352 (hU : PolynomialRingsNs994) (M K : ArtinGaloisNs1088 g) (s : Set (complexAnalyticDef_90 g)) :
    IsAnalyticMatrixMatrixEqPred ℂ (fun w : complexAnalyticDef_90 g => M * sym w + K) s := by
  have hM : IsAnalyticMatrixMatrixEqPred ℂ (fun _ : complexAnalyticDef_90 g => M) s := fun i j w _ => analyticAt_const
  have hp := ((hU ℂ (complexAnalyticDef_90 g) s).1 (Fin g) (Fin g) (Fin g) _ _ hM (complex_analytic_eq_lem_256 s)).1
  intro i j w hw
  exact (hp i j w hw).add analyticAt_const

private lemma core_arithmetic_prop_of_det_lem_2 (hU : PolynomialRingsNs994) (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) (hN : (den γ.1 (sym v)).det ≠ 0) :
    AnalyticAt ℂ (complexAnalyticDef_36 γ) v := by
  have hX := core_arithmetic_eq_lem_17352 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) {v}
  have hD := core_arithmetic_eq_lem_17352 hU ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
    ((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) {v}
  have hI := ((hU ℂ (complexAnalyticDef_90 g) {v}).2.2 (Fin g) _ hD).2.2 (fun w hw => by
    rw [Set.mem_singleton_iff.mp hw]; exact hN)
  have hP := ((hU ℂ (complexAnalyticDef_90 g) {v}).1 (Fin g) (Fin g) (Fin g) _ _ hX hI).1
  exact analyticAt_pi_iff.mpr fun p => hP p.1.1 p.1.2 v rfl

theorem core_arithmetic_eq_lem_9796 : IsComplexAnalyticEqPred224 := by
  intro hU g v
  refine ⟨?_, fun γ hN => ?_⟩
  · have h1 : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 (sym v) = sym v := by
      have e : ((1 : IsMultiplicativeSpectrumPoint g).1).map (Int.cast : ℤ → ℂ) = fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
        exact Matrix.map_one _ Int.cast_zero Int.cast_one
      simp only [arithmeticAction, den]
      rw [e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂]
      simp
    simp only [complexAnalyticDef_36, h1, core_arithmetic_eq_lem_766]
  have hsym : sym (complexAnalyticDef_36 γ v) = arithmeticAction γ.1 (sym v) :=
    matrix_eq_lem_2478 _ (core_arithmetic_prop_of_det_lem_4 γ _ (abs_eq_lem_972 v) hN)
  refine ⟨core_arithmetic_prop_of_det_lem_2 hU γ v hN, hsym, ?_, fun γ' => ?_⟩
  · rw [hsym]
    exact core_arithmetic_eq_of_det_lem_46 γ (sym v) hN
  · have e := core_arithmetic_eq_of_det_lem_20 γ' γ (sym v) hN
    rw [matrix_linear_eq_lem_4532] at e
    obtain ⟨e1, e2⟩ := fromRows_inj e
    refine ⟨by rw [hsym]; exact e2, ?_⟩
    show mvpolyPolySuppDef_10 _ = mvpolyPolySuppDef_10 (arithmeticAction γ'.1 (sym (complexAnalyticDef_36 γ v)))
    rw [hsym]
    congr 1
    change mvpolyPolyMvpolyDef_170 (γ' * γ).1 (sym v) * (den (γ' * γ).1 (sym v))⁻¹ =
      mvpolyPolyMvpolyDef_170 γ'.1 (arithmeticAction γ.1 (sym v)) * (den γ'.1 (arithmeticAction γ.1 (sym v)))⁻¹
    rw [e1, e2, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (den γ.1 (sym v)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.one_mul]

end MatrixLinearNs2372.MatrixLinearNs1428
