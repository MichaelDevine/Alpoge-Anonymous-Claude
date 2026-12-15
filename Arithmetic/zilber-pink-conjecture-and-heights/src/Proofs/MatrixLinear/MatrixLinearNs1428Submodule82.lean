import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

variable {g : ℕ}

private def submoduleDef_82 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g R → AbelianHeightsNs14 g R :=
  fun b => complexAnalyticDef_136 R γ b - b

private def submoduleDef_146 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) :
    Submodule ℚ (AbelianHeightsNs14 g R → AbelianHeightsNs14 g R) :=
  Submodule.span ℚ (submoduleDef_82 R '' (Γ : Set (IsMultiplicativeSpectrumPoint g)))

private def matrixDef_420 (R : Type) [Field R] [CharZero R] (a : AbelianHeightsNs14 g ℚ) : AbelianHeightsNs14 g R → AbelianHeightsNs14 g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma matrix_eq_lem_1714 (R : Type) [Field R] [CharZero R] (a : AbelianHeightsNs14 g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma matrix_eq_lem_660 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) :
    complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma matrix_linear_eq_lem_230 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g R) :
    complexAnalyticDef_136 R (γ * δ) b = complexAnalyticDef_136 R γ (complexAnalyticDef_136 R δ b) := by
  simp only [complexAnalyticDef_136, _root_.mul_inv_rev, matrix_eq_lem_660, Matrix.mul_assoc]

private lemma matrix_linear_eq_lem_8560 (R : Type) [CommRing R] (γ : IsMultiplicativeSpectrumPoint g) (x y : AbelianHeightsNs14 g R) :
    complexAnalyticDef_136 R γ (x + y) = complexAnalyticDef_136 R γ x + complexAnalyticDef_136 R γ y := by
  simp only [complexAnalyticDef_136, Matrix.mul_add, Matrix.add_mul]

private lemma matrix_linear_eq_lem_12572 (R : Type) [Field R] [CharZero R] (γ : IsMultiplicativeSpectrumPoint g) (q : ℚ) (x : AbelianHeightsNs14 g R) :
    complexAnalyticDef_136 R γ (q • x) = q • complexAnalyticDef_136 R γ x := by
  simp only [complexAnalyticDef_136, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma matrix_linear_eq_lem_9300 (R : Type) [CommRing R] (γ δ : IsMultiplicativeSpectrumPoint g) :
    submoduleDef_82 R γ ∘ submoduleDef_82 R δ = submoduleDef_82 R (γ * δ) - submoduleDef_82 R γ - submoduleDef_82 R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, submoduleDef_82, matrix_linear_eq_lem_230]
  rw [show complexAnalyticDef_136 R γ (complexAnalyticDef_136 R δ b - b) = complexAnalyticDef_136 R γ (complexAnalyticDef_136 R δ b) - complexAnalyticDef_136 R γ b by
    simp only [complexAnalyticDef_136, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma matrix_linear_mem_lem_1732 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (IsMultiplicativeSpectrumPoint g))
    {f h : AbelianHeightsNs14 g R → AbelianHeightsNs14 g R} (hf : f ∈ submoduleDef_146 R Γ) (hh : h ∈ submoduleDef_146 R Γ) :
    f ∘ h ∈ submoduleDef_146 R Γ := by
  have generator : ∀ γ ∈ Γ, submoduleDef_82 R γ ∘ h ∈ submoduleDef_146 R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [matrix_linear_eq_lem_9300]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have witt_subspace_eq_zero_lem_174 : submoduleDef_82 R γ ∘ (0 : AbelianHeightsNs14 g R → AbelianHeightsNs14 g R) = 0 := by
        funext b
        simp [submoduleDef_82, complexAnalyticDef_136]
      rw [witt_subspace_eq_zero_lem_174]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have matrix_linear_le_lem_250 : submoduleDef_82 R γ ∘ (x + y) = submoduleDef_82 R γ ∘ x + submoduleDef_82 R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, submoduleDef_82, matrix_linear_eq_lem_8560]
        abel
      rw [matrix_linear_le_lem_250]
      exact add_mem hx hy
    | smul q x _ hx =>
      have supp_deg_mem_lem : submoduleDef_82 R γ ∘ (q • x) = q • (submoduleDef_82 R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, submoduleDef_82, matrix_linear_eq_lem_12572, smul_sub]
      rw [supp_deg_mem_lem]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma matrix_linear_iff_lem_838 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (a : AbelianHeightsNs14 g ℚ) :
    IsMatrixSumExistsPred6 R Γ a ↔ matrixDef_420 R a ∈ submoduleDef_146 R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : matrixDef_420 R a = ∑ γ ∈ s, c γ • submoduleDef_82 R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, h_step_hyp_15620⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun h_step_hyp_15620 b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma matrix_linear_eq_lem_8162 (R : Type) [Field R] [CharZero R] (a a' : AbelianHeightsNs14 g ℚ) :
    matrixDef_420 R (a + a') = matrixDef_420 R a + matrixDef_420 R a' := by
  funext b
  simp only [matrixDef_420, matrix_eq_lem_1714, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma matrix_linear_eq_lem_11514 (R : Type) [Field R] [CharZero R] (q : ℚ) (a : AbelianHeightsNs14 g ℚ) :
    matrixDef_420 R (q • a) = q • matrixDef_420 R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [matrixDef_420, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma matrix_linear_eq_lem_10308 (R : Type) [Field R] [CharZero R] (a a' : AbelianHeightsNs14 g ℚ) :
    matrixDef_420 R (a * a' - a' * a) =
      matrixDef_420 R a ∘ matrixDef_420 R a' - matrixDef_420 R a' ∘ matrixDef_420 R a := by
  funext b
  simp only [matrixDef_420, matrix_eq_lem_1714, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma matrix_linear_prop_lem_132 {a a' : AbelianHeightsNs14 g ℚ} (ha : IsMatrixMatrixEqZeroPred2 a) (ha' : IsMatrixMatrixEqZeroPred2 a') :
    IsMatrixMatrixEqZeroPred2 (a * a' - a' * a) := by
  unfold IsMatrixMatrixEqZeroPred2 at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def matrixLinearDef_222 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ) where
  carrier := {a | IsMatrixMatrixEqZeroPred2 a ∧ IsMatrixSumExistsPred6 ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold IsMatrixMatrixEqZeroPred2 at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [matrix_linear_iff_lem_838] at *
      rw [matrix_linear_eq_lem_8162]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [IsMatrixMatrixEqZeroPred2], ?_⟩
    rw [matrix_linear_iff_lem_838]
    have witt_subspace_eq_zero_lem_174 : matrixDef_420 ℚ (0 : AbelianHeightsNs14 g ℚ) = 0 := by
      funext b
      simp [matrixDef_420]
    rw [witt_subspace_eq_zero_lem_174]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold IsMatrixMatrixEqZeroPred2 at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [matrix_linear_iff_lem_838] at *
      rw [matrix_linear_eq_lem_11514]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨matrix_linear_prop_lem_132 ha ha', ?_⟩
    rw [matrix_linear_iff_lem_838] at *
    rw [matrix_linear_eq_lem_10308]
    exact sub_mem (matrix_linear_mem_lem_1732 ℚ Γ hs hs') (matrix_linear_mem_lem_1732 ℚ Γ hs' hs)

private lemma matrix_linear_eq_lem_5212 (R : Type) [Field R] [CharZero R] (γ : IsMultiplicativeSpectrumPoint g) (b : AbelianHeightsNs14 g ℚ) :
    (complexAnalyticDef_136 ℚ γ b).map (Rat.cast : ℚ → R) = complexAnalyticDef_136 R γ (b.map (Rat.cast : ℚ → R)) := by
  have mvpoly_poly_submodule_exists_lem_6 : ∀ δ : IsMultiplicativeSpectrumPoint g, (complexAnalyticDef_30 ℚ δ).map (Rat.cast : ℚ → R) = complexAnalyticDef_30 R δ := by
    intro δ
    ext i j
    simp [complexAnalyticDef_30]
  simp only [complexAnalyticDef_136, matrix_eq_lem_1714, map_mul] at mvpoly_poly_submodule_exists_lem_6 ⊢
  rw [mvpoly_poly_submodule_exists_lem_6, mvpoly_poly_submodule_exists_lem_6]

private lemma matrix_linear_prop_lem_774 (R : Type) [Field R] [CharZero R] (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (a : AbelianHeightsNs14 g ℚ)
    (h : IsMatrixSumExistsPred6 ℚ Γ a) : IsMatrixSumExistsPred6 R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : AbelianHeightsNs14 g R →ₗ[R] AbelianHeightsNs14 g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (complexAnalyticDef_30 R γ) ∘ₗ LinearMap.mulRight R (complexAnalyticDef_30 R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (complexAnalyticDef_136 R γ x - x) := by
    intro x
    simp [F, complexAnalyticDef_136, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have ideal_mem_lem_130 : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have h_prod_hyp_2 : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have supp_deg_mem_lem : ∀ (q : ℚ) (M : AbelianHeightsNs14 g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : IsMultiplicativeSpectrumPoint g) (M : AbelianHeightsNs14 g ℚ),
        (Rat.castHom R).mapMatrix (complexAnalyticDef_136 ℚ γ M) = complexAnalyticDef_136 R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => matrix_linear_eq_lem_5212 R γ M
    simp only [matrix_eq_lem_1714, map_sub, map_mul, map_sum, ideal_mem_lem_130, Rat.cast_id, supp_deg_mem_lem, hconj,
      h_prod_hyp_2] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have witt_subspace_eq_zero_lem_174 : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at witt_subspace_eq_zero_lem_174
  exact sub_eq_zero.1 witt_subspace_eq_zero_lem_174

theorem matrix_linear_eq_lem_4048 : IsComplexAnalyticIffPred10 := by
  intro g Γ
  exact ⟨⟨matrixLinearDef_222 Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨matrix_linear_prop_lem_774 ℝ Γ a ha, matrix_linear_prop_lem_774 ℂ Γ a ha⟩⟩

end MatrixLinearNs2372.MatrixLinearNs1428
