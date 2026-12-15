module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma witt_subspace_eq_of_mvpoly_poly_lem_290 {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (polynomialRingsDef_1158 g M) d) (κ : ℂ)
    (u v : CoreArithmeticNs3768 g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, polynomialRingsDef_1158]
  ring

private lemma witt_subspace_eq_of_mvpoly_poly_lem_452 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (y : CoreArithmeticNs3768 g M → L)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    mvpolyPolyDef_88 s τ σ ε (mvpolyPolyMvpolyDef_166 y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * matrixDef_362 M τ z (σ c)) P := by
  unfold mvpolyPolyDef_88 mvpolyPolyMvpolyDef_166
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma diff_eq_of_matrix_lem_30 (hAn : IsAnalyticMatrixEqPred)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : ℂ) (c : CoreArithmeticNs3768 g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * matrixDef_362 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma matrix_det_deriv_eq_lem_6 (hAn : IsAnalyticMatrixEqPred) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * matrixDef_362 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * matrixDef_362 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * matrixDef_878 M τ z (σ ∘ I) := by
  have h_eq_hyp_8270 : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * matrixDef_362 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * matrixDef_362 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (matrixDef_362 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => matrixDef_362 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [h_eq_hyp_8270, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem coeff_eq_lem_282 : IsPolynomialRingsEqPred364 := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ h_le_hyp_9082 h_step_hyp_55088 h_step_hyp_46074
    hcoeff hτ hε det_exists_lem_30 hconst coreArithmeticDef_2274
  have h_step_hyp_15808 : ∀ z, matrixDef_64 M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * matrixDef_362 M τ' z (σ c) := by
    intro z
    unfold matrixDef_64
    rw [← hconst]
  have zmodDef_48 : ∀ P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) L,
      P.IsWeightedHomogeneous (polynomialRingsDef_1158 g M) d → ∀ z,
      eval (matrixDef_64 M τ' σ ε z) (P.map s) =
        κ ^ d * mvpolyPolyDef_88 s τ' σ ε (mvpolyPolyMvpolyDef_166 y P) z := by
    intro P hP z
    rw [eval_map, h_step_hyp_15808, witt_subspace_eq_of_mvpoly_poly_lem_290 s P hP, witt_subspace_eq_of_mvpoly_poly_lem_452]
  have hb : ε b * matrixDef_668 M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have h_step_hyp_26342 : ρ (mvpolyPolyMvpolyDef_166 y A * C (y b ^ 2)) =
      ρ (mvpolyPolyMvpolyDef_166 y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have h_step_hyp_31058 : ρ (mvpolyPolyMvpolyDef_166 y A * C (y b ^ 2)) ≠ 0 := by
    rw [h_step_hyp_26342]
    exact mul_ne_zero h_le_hyp_9082 ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨h_step_hyp_48448, h_step_hyp_6640, -⟩ := hR g M L F ρ s τ' σ ε hτ hε det_exists_lem_30 (mvpolyPolyMvpolyDef_166 y B)
    (mvpolyPolyMvpolyDef_166 y A * C (y b ^ 2)) h_step_hyp_31058
  obtain ⟨h_ne_zero_hyp_946, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε det_exists_lem_30 (X (I none)) (X (I none)) h_step_hyp_55088
  have diff_deriv_eq_lem_12 : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (mvpolyPolyDef_1036 s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => mvpolyPolyDef_88 s τ' σ ε (X (I (some j))) w /
          mvpolyPolyDef_88 s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε det_exists_lem_30 _ _ h_step_hyp_55088).2.2
  filter_upwards [h_step_hyp_48448, h_step_hyp_6640, h_ne_zero_hyp_946, diff_deriv_eq_lem_12] with z hQz core_arithmetic_eq_of_has_deriv_lem_2 h_step_hyp_61844 h_norm_lt_hyp_44
  have h_coeff_eq_hyp_18 : ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) =
      ρ (mvpolyPolyMvpolyDef_166 y B) / ρ (mvpolyPolyMvpolyDef_166 y A * C (y b ^ 2)) := by
    rw [hcoeff, h_step_hyp_26342]
  rw [mvpolyPolyDef_88, eval₂_X] at h_step_hyp_61844
  have hW := hWr g (fun t w => ε (I t) * matrixDef_362 M τ' w (σ (I t))) z
    (fun t => diff_eq_of_matrix_lem_30 hAn hτ _ _ z) h_step_hyp_61844
  rw [matrix_det_deriv_eq_lem_6 hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyPolyDef_1036 s τ' σ ε ρ ((m.coord j : mvpolyPolyDef_804 hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * matrixDef_362 M τ' w (σ (I (some j))) /
          (ε (I none) * matrixDef_362 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [h_step_hyp_46074 j, h_norm_lt_hyp_44 j]
    simp [mvpolyPolyDef_88]
  have h_eq_hyp_7032 : mvpolyPolyDef_88 s τ' σ ε (mvpolyPolyMvpolyDef_166 y A * C (y b ^ 2)) z =
      mvpolyPolyDef_88 s τ' σ ε (mvpolyPolyMvpolyDef_166 y A) z * s (y b) ^ 2 := by
    simp [mvpolyPolyDef_88, eval₂_mul]
  have hI := coreArithmeticDef_2274 z
  rw [zmodDef_48 B hB.1 z, zmodDef_48 A hA.1 z, hb] at hI
  unfold mvpolyPolyDef_400
  rw [h_coeff_eq_hyp_18, core_arithmetic_eq_of_has_deriv_lem_2, hD, h_eq_hyp_7032]
  rw [h_eq_hyp_7032] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) h_step_hyp_61844))
  linear_combination (κ ^ d * mvpolyPolyDef_88 s τ' σ ε (mvpolyPolyMvpolyDef_166 y B) z) * hW + hI

end Arithmetic2.AbelianHeights
