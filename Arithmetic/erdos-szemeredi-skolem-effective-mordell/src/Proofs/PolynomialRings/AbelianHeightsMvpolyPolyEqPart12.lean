module

public import Proofs.PolynomialRings.AbelianHeightsMatrix220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem mvpoly_poly_eq_of_matrix_lem_6 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixSumMatrixDef_22 τ 0 = τ := by
  simp [matrixSumMatrixDef_22]

private theorem sum_eq_lem_1652 {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

private theorem polynomial_rings_eq_of_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : CoreArithmeticNs3768 g M}
    {L : (matrixDef_580 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) L 0) (p : matrixDef_580 g) :
    L (Pi.single p 1) = 2 * Real.pi * I * matrixDef_464 M τ c p := by
  have h_step_hyp_45128 : (fun t : ℂ => matrixDef_668 M (τ + t • matrixDef_632 p) c) =
      (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ) := by
    funext t
    simp [matrixSumMatrixDef_22, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : matrixDef_580 g → ℂ)
  have h2 : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← h_step_hyp_45128] at hd
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [matrixDef_464, hd.deriv, mul_div_cancel₀ _ h_ne_zero_hyp_818]

private theorem polynomial_rings_eq_of_matrix_lem_12 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) :
    (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => matrixDef_220 M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * matrixDef_668 M (matrixSumMatrixDef_22 τ w.1) c := by
  funext w
  simp only [matrixDef_220, matrixDef_34, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, matrixDef_484]

private theorem polynomial_rings_eq_of_matrix_lem_66 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) :
    (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => matrixDef_220 M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * matrixDef_362 M (matrixSumMatrixDef_22 τ w.1) w.2.1 c := by
  funext w
  simp only [matrixDef_220, matrixDef_34, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem polynomial_rings_prop_of_matrix_lem_8 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : CoreArithmeticNs3768 g M, ContDiffOn ℂ 1
      (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) => matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (matrixDef_220 M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [polynomial_rings_eq_of_matrix_lem_12]
    have hmaps : Set.MapsTo
        (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixDef_668 M (matrixSumMatrixDef_22 τ w.1) c)
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, matrixDef_668] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [polynomial_rings_eq_of_matrix_lem_66]
    have hmaps : Set.MapsTo
        (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ w.1) w.2.1 c)
        (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem deriv_inj_prop_of_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : CoreArithmeticNs3768 g M, ContDiffOn ℂ 1
      (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) => matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : matrixDetMatrixDef_8 M τ f ≠ 0)
    {J : Option (Fin g) → CoreArithmeticNs3768 g M} (matrix_eq_zero_lem_168 : matrixDef_878 M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (matrixDef_220 M τ) (0, z₀, 1, 1)) := by
  set w₀ : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : CoreArithmeticNs3768 g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) => matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have h_step_hyp_19098 : IsOpen (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (matrixDef_220 M τ) w₀ :=
    ((polynomial_rings_prop_of_matrix_lem_8 hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (h_step_hyp_19098.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : CoreArithmeticNs3768 g M,
      DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0 := fun c => by
    have h_step_hyp_18170 : DifferentiableAt ℂ (fun t : matrixDef_580 g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : matrixDef_580 g → ℂ) h_step_hyp_18170
    simpa only [Function.comp_def, id_eq, matrixDef_668] using h
  set L := fderiv ℂ (matrixDef_220 M τ) w₀
  have hs : HasFDerivAt (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have h_step_hyp_18114 : HasFDerivAt (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have val_fld_5668 : ∀ (u : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : CoreArithmeticNs3768 g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0 u.1 +
        matrixDef_668 M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [polynomial_rings_eq_of_matrix_lem_12] at h1
    have h_ne_zero_hyp_1598 : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c)
        (fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have core_arithmetic_exists_lem_828 := h_ne_zero_hyp_1598.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixDef_668 M (matrixSumMatrixDef_22 τ w.1) c)
        ((fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using core_arithmetic_exists_lem_828
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, mvpoly_poly_eq_of_matrix_lem_6, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : CoreArithmeticNs3768 g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        matrixDef_362 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [polynomial_rings_eq_of_matrix_lem_66] at h1
    have core_arithmetic_exists_lem_828 := (hφ c z₀).hasFDerivAt.comp w₀ h_step_hyp_18114
    have hd : HasFDerivAt (fun w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
          matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (matrixDef_580 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using core_arithmetic_exists_lem_828
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      mvpoly_poly_eq_of_matrix_lem_6, one_mul] at h3
    rw [h3]
  have hz : ∀ c : CoreArithmeticNs3768 g M, fderiv ℂ (fun z => matrixDef_362 M τ z c) z₀ =
      (fderiv ℂ (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (matrixDef_580 g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (matrixDef_580 g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => matrixDef_362 M τ z c) =
        (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
          matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) ∘ Prod.mk (0 : matrixDef_580 g → ℂ) := by
      funext z
      simp [mvpoly_poly_eq_of_matrix_lem_6]
    rw [he]
    exact h.fderiv
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (matrixDef_580 g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have h_eq_hyp_822 : (Matrix.of fun a t : Option (matrixDef_580 g) =>
      t.elim (matrixDef_668 M τ (f a)) fun p => matrixDef_464 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := val_fld_5668 u (f a)
    rw [hu, sum_eq_lem_1652] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, matrixDef_464 M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [polynomial_rings_eq_of_matrix_lem (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf h_eq_hyp_822
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have matrix_linear_exists_lem_1318 : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left h_ne_zero_hyp_818
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have h_step_hyp_31994 : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (matrixDef_362 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => matrixDef_362 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, matrix_linear_exists_lem_1318] at h
    have matrixLinearDef_1242 : fderiv ℂ (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
        matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 (J a)) (0, z₀) ((0 : matrixDef_580 g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => matrixDef_362 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
          matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 (J a)) (0, z₀) ((0 : matrixDef_580 g → ℂ), u.2.1) =
          fderiv ℂ (fun w => matrixDef_362 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, sum_eq_lem_1652]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - matrixLinearDef_1242
  have core_arithmetic_eq_lem_15176 := Matrix.eq_zero_of_mulVec_eq_zero matrix_eq_zero_lem_168 h_step_hyp_31994
  have hr0 : u.2.2.2 = 0 := congrFun core_arithmetic_eq_lem_15176 none
  have h_step_hyp_21172 : u.2.1 = 0 := funext fun j => congrFun core_arithmetic_eq_lem_15176 (some j)
  exact Prod.ext matrix_linear_exists_lem_1318 (Prod.ext h_step_hyp_21172 (Prod.ext hs0 hr0))

theorem polynomial_rings_eq_lem_2840 : IsPolynomialRingsEqPred174 := by
  intro h_step_hyp_57642 h_step_hyp_52386 h_mem_hyp_3848 g
  obtain ⟨M₁, hM₁, hF⟩ := h_step_hyp_57642 g
  obtain ⟨M₂, hM₂, IsConvexMeasureExistsPred82⟩ := h_step_hyp_52386 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := h_mem_hyp_3848 g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := IsConvexMeasureExistsPred82 M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, polynomial_rings_prop_of_matrix_lem_8 hC, deriv_inj_prop_of_matrix_lem hε hC hf matrix_eq_zero_lem_168⟩

end Arithmetic2.AbelianHeights
