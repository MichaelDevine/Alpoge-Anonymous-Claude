module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_eq_of_mvpoly_ring_hom_lem_20 {L : Type} [CommSemiring L] (s : L →+* ℂ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L) {d : ℕ}
    (hP : P.IsWeightedHomogeneous (auxDef_12986 g M) d) (κ : ℂ)
    (u v : aux_sym_10374 g M → ℂ) :
    eval₂ s (Sum.elim (κ • u) v) P = κ ^ d * eval₂ s (Sum.elim u v) P := by
  classical
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← hP (mem_support_iff.mp hn)]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sum_type, auxDef_12986]
  ring

private lemma eval_of_mvpoly_matrix_lem_4 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (y : aux_sym_10374 g M → L)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε (mvpolyAevalDef_41 y P) z =
      eval₂ s (Sum.elim (s ∘ y) fun c => ε c * aux_sym_3667 M τ z (σ c)) P := by
  unfold mvpolyMatrixRingHomDef_3 mvpolyAevalDef_41
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · ext a; simp [MvPolynomial.algebraMap_eq]
  · ext (c | c) <;> simp

private lemma complex_deriv_of_matrix_lem_35 (hAn : matrixComplexDef_198)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : ℂ) (c : aux_sym_10374 g M)
    (z : Fin g → ℂ) : DifferentiableAt ℂ (fun w => a * aux_sym_3667 M τ w c) z :=
  ((hAn g M τ hτ c z (Set.mem_univ _)).differentiableAt).const_mul a

private lemma matrix_det_lem_14 (hAn : matrixComplexDef_198) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) (z : Fin g → ℂ) :
    (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * aux_sym_3667 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * aux_sym_3667 M τ w (σ (I s))) z (Pi.single k 1)).det =
      (∏ t, ε (I t)) * matrixDetComplexDef_71 M τ z (σ ∘ I) := by
  have h_step_47478 : (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * aux_sym_3667 M τ z (σ (I s))) fun k =>
          fderiv ℂ (fun w => ε (I s) * aux_sym_3667 M τ w (σ (I s))) z (Pi.single k 1)) =
      Matrix.diagonal (fun s => ε (I s)) * Matrix.of fun s t : Option (Fin g) =>
        t.elim (aux_sym_3667 M τ z ((σ ∘ I) s)) fun k =>
          fderiv ℂ (fun w => aux_sym_3667 M τ w ((σ ∘ I) s)) z (Pi.single k 1) := by
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none => simp
    | some k =>
      simp only [Matrix.of_apply, Option.elim_some, Function.comp_apply]
      rw [fderiv_const_mul ((hAn g M τ hτ _ z (Set.mem_univ _)).differentiableAt)]
      simp
  rw [h_step_47478, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem aux_lem_9102 : auxDef_3547 := by
  intro hR hWr hAn g M hM L _ y F _ _ ρ m I b A B d e s τ' σ ε κ hA hB hyb hκ h_step_32397 h_step_48762 h_step_40667
    hcoeff hτ hε aux_sym_5181 hconst aux_sym_8526
  have h_step_13947 : ∀ z, matrixComplexDef_12 M τ' σ ε z =
      Sum.elim (κ • (s ∘ y)) fun c => ε c * aux_sym_3667 M τ' z (σ c) := by
    intro z
    unfold matrixComplexDef_12
    rw [← hconst]
  have aux_sym_1515 : ∀ P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) L,
      P.IsWeightedHomogeneous (auxDef_12986 g M) d → ∀ z,
      eval (matrixComplexDef_12 M τ' σ ε z) (P.map s) =
        κ ^ d * mvpolyMatrixRingHomDef_3 s τ' σ ε (mvpolyAevalDef_41 y P) z := by
    intro P hP z
    rw [eval_map, h_step_13947, eval_eq_of_mvpoly_ring_hom_lem_20 s P hP, eval_of_mvpoly_matrix_lem_4]
  have hb : ε b * matrixComplexDef_138 M τ' (σ b) = κ * s (y b) := by
    simpa using congrFun hconst b
  have h_step_23285 : ρ (mvpolyAevalDef_41 y A * C (y b ^ 2)) =
      ρ (mvpolyAevalDef_41 y A) * algebraMap L F (y b ^ 2) := by
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have h_step_27403 : ρ (mvpolyAevalDef_41 y A * C (y b ^ 2)) ≠ 0 := by
    rw [h_step_23285]
    exact mul_ne_zero h_step_32397 ((map_ne_zero _).mpr (pow_ne_zero 2 hyb))
  obtain ⟨h_step_42869, h_step_5801, -⟩ := hR g M L F ρ s τ' σ ε hτ hε aux_sym_5181 (mvpolyAevalDef_41 y B)
    (mvpolyAevalDef_41 y A * C (y b ^ 2)) h_step_27403
  obtain ⟨h_step_26379, -, -⟩ := hR g M L F ρ s τ' σ ε hτ hε aux_sym_5181 (X (I none)) (X (I none)) h_step_48762
  have aux_sym_2511 : ∀ᵐ z, ∀ j : Fin g,
      fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ' σ ε ρ (ρ (X (I (some j))) / ρ (X (I none)))) z =
        fderiv ℂ (fun w => mvpolyMatrixRingHomDef_3 s τ' σ ε (X (I (some j))) w /
          mvpolyMatrixRingHomDef_3 s τ' σ ε (X (I none)) w) z :=
    ae_all_iff.mpr fun j => (hR g M L F ρ s τ' σ ε hτ hε aux_sym_5181 _ _ h_step_48762).2.2
  filter_upwards [h_step_42869, h_step_5801, h_step_26379, aux_sym_2511] with z hQz aux_sym_8919 h_step_54736 h_step_24935
  have h_step_12391 : ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
      ρ (mvpolyAevalDef_41 y B) / ρ (mvpolyAevalDef_41 y A * C (y b ^ 2)) := by
    rw [hcoeff, h_step_23285]
  rw [mvpolyMatrixRingHomDef_3, eval₂_X] at h_step_54736
  have hW := hWr g (fun t w => ε (I t) * aux_sym_3667 M τ' w (σ (I t))) z
    (fun t => complex_deriv_of_matrix_lem_35 hAn hτ _ _ z) h_step_54736
  rw [matrix_det_lem_14 hAn hτ σ ε I z] at hW
  have hD : (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ' σ ε ρ ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
        (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g => fderiv ℂ (fun w =>
        ε (I (some j)) * aux_sym_3667 M τ' w (σ (I (some j))) /
          (ε (I none) * aux_sym_3667 M τ' w (σ (I none)))) z (Pi.single k 1)).det := by
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [h_step_40667 j, h_step_24935 j]
    simp [mvpolyMatrixRingHomDef_3]
  have h_step_40344 : mvpolyMatrixRingHomDef_3 s τ' σ ε (mvpolyAevalDef_41 y A * C (y b ^ 2)) z =
      mvpolyMatrixRingHomDef_3 s τ' σ ε (mvpolyAevalDef_41 y A) z * s (y b) ^ 2 := by
    simp [mvpolyMatrixRingHomDef_3, eval₂_mul]
  have hI := aux_sym_8526 z
  rw [aux_sym_1515 B hB.1 z, aux_sym_1515 A hA.1 z, hb] at hI
  unfold mvpolyMatrixDetDef_8
  rw [h_step_12391, aux_sym_8919, hD, h_step_40344]
  rw [h_step_40344] at hQz
  rw [div_mul_eq_mul_div, div_eq_iff hQz]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hκ) (pow_ne_zero (g + 1) h_step_54736))
  linear_combination (κ ^ d * mvpolyMatrixRingHomDef_3 s τ' σ ε (mvpolyAevalDef_41 y B) z) * hW + hI

end aux_sym_5167.aux_sym_6953
