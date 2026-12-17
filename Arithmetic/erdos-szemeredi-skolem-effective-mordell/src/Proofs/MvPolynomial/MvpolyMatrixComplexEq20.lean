module

public import Proofs.MvPolynomial.MvpolyMatrixIdeal14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eq_of_matrix_complex_lem_62 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixComplexSumDef_16 τ 0 = τ := by
  simp [matrixComplexSumDef_16]

private theorem sum_eq_of_complex_lem_65 {ι : Type} [Fintype ι] [DecidableEq ι]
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

private theorem eq_of_matrix_complex_lem_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : aux_sym_10374 g M}
    {L : (auxDef_8359 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) L 0) (p : auxDef_8359 g) :
    L (Pi.single p 1) = 2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p := by
  have h_step_39849 : (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 p) c) =
      (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ) := by
    funext t
    simp [matrixComplexSumDef_16, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : auxDef_8359 g → ℂ)
  have h2 : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← h_step_39849] at hd
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [matrixComplexDerivDef_16, hd.deriv, mul_div_cancel₀ _ h_step_23083]

private theorem complex_of_matrix_lem_7 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => matrixComplexDef_41 M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.1) c := by
  funext w
  simp only [matrixComplexDef_41, aux_sym_534, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, aux_sym_5297]

private theorem complex_of_matrix_lem_28 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => matrixComplexDef_41 M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * aux_sym_3667 M (matrixComplexSumDef_16 τ w.1) w.2.1 c := by
  funext w
  simp only [matrixComplexDef_41, aux_sym_534, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem complex_dist_of_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : aux_sym_10374 g M, ContDiffOn ℂ 1
      (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) => aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (matrixComplexDef_41 M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [complex_of_matrix_lem_7]
    have hmaps : Set.MapsTo
        (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.1) c)
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, matrixComplexDef_138] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [complex_of_matrix_lem_28]
    have hmaps : Set.MapsTo
        (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ w.1) w.2.1 c)
        (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem complex_deriv_injective_of_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : aux_sym_10374 g M, ContDiffOn ℂ 1
      (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) => aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : auxDef_8630 M τ f ≠ 0)
    {J : Option (Fin g) → aux_sym_10374 g M} (aux_sym_5952 : matrixDetComplexDef_71 M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (matrixComplexDef_41 M τ) (0, z₀, 1, 1)) := by
  set w₀ : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : aux_sym_10374 g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) => aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have h_step_16893 : IsOpen (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (matrixComplexDef_41 M τ) w₀ :=
    ((complex_dist_of_matrix_lem hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (h_step_16893.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : aux_sym_10374 g M,
      DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0 := fun c => by
    have h_step_16059 : DifferentiableAt ℂ (fun t : auxDef_8359 g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : auxDef_8359 g → ℂ) h_step_16059
    simpa only [Function.comp_def, id_eq, matrixComplexDef_138] using h
  set L := fderiv ℂ (matrixComplexDef_41 M τ) w₀
  have hs : HasFDerivAt (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have h_step_16013 : HasFDerivAt (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have aux_sym_9303 : ∀ (u : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : aux_sym_10374 g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0 u.1 +
        matrixComplexDef_138 M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [complex_of_matrix_lem_7] at h1
    have h_step_43690 : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c)
        (fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have aux_sym_6653 := h_step_43690.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.1) c)
        ((fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using aux_sym_6653
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, eq_of_matrix_complex_lem_62, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : aux_sym_10374 g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        aux_sym_3667 M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [complex_of_matrix_lem_28] at h1
    have aux_sym_6653 := (hφ c z₀).hasFDerivAt.comp w₀ h_step_16013
    have hd : HasFDerivAt (fun w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
          aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (auxDef_8359 g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using aux_sym_6653
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      eq_of_matrix_complex_lem_62, one_mul] at h3
    rw [h3]
  have hz : ∀ c : aux_sym_10374 g M, fderiv ℂ (fun z => aux_sym_3667 M τ z c) z₀ =
      (fderiv ℂ (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (auxDef_8359 g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (auxDef_8359 g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => aux_sym_3667 M τ z c) =
        (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
          aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) ∘ Prod.mk (0 : auxDef_8359 g → ℂ) := by
      funext z
      simp [eq_of_matrix_complex_lem_62]
    rw [he]
    exact h.fderiv
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (auxDef_8359 g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have h_step_4910 : (Matrix.of fun a t : Option (auxDef_8359 g) =>
      t.elim (matrixComplexDef_138 M τ (f a)) fun p => matrixComplexDerivDef_16 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := aux_sym_9303 u (f a)
    rw [hu, sum_eq_of_complex_lem_65] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, matrixComplexDerivDef_16 M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [eq_of_matrix_complex_lem_3 (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf h_step_4910
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have aux_sym_9449 : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left h_step_23083
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have h_step_28211 : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (aux_sym_3667 M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => aux_sym_3667 M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, aux_sym_9449] at h
    have aux_sym_8385 : fderiv ℂ (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 (J a)) (0, z₀) ((0 : auxDef_8359 g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => aux_sym_3667 M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
          aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 (J a)) (0, z₀) ((0 : auxDef_8359 g → ℂ), u.2.1) =
          fderiv ℂ (fun w => aux_sym_3667 M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, sum_eq_of_complex_lem_65]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - aux_sym_8385
  have aux_sym_6589 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_5952 h_step_28211
  have hr0 : u.2.2.2 = 0 := congrFun aux_sym_6589 none
  have h_step_18726 : u.2.1 = 0 := funext fun j => congrFun aux_sym_6589 (some j)
  exact Prod.ext aux_sym_9449 (Prod.ext h_step_18726 (Prod.ext hs0 hr0))

theorem aux_lem_12839 : auxDef_1903 := by
  intro h_step_51014 h_step_46362 h_step_49295 g
  obtain ⟨M₁, hM₁, hF⟩ := h_step_51014 g
  obtain ⟨M₂, hM₂, aux_sym_5944⟩ := h_step_46362 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := h_step_49295 g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, aux_sym_5952⟩ := aux_sym_5944 M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, complex_dist_of_matrix_lem hC, complex_deriv_injective_of_matrix_lem hε hC hf aux_sym_5952⟩

end aux_sym_5167.aux_sym_6953
