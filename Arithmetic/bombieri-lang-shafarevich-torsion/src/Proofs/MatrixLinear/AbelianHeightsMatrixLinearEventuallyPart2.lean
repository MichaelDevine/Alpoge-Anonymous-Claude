module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624
public import Proofs.MatrixLinear.AbelianHeightsMatrixSumMatrixPart2

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem matrix_linear_eventually_of_cont_matrix_lem {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, h_lt_hyp_2004⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using h_lt_hyp_2004 hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem matrix_linear_prop_of_matrix_lem_32 (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem matrix_linear_mem_of_matrix_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel τ) :
    τ ∈ matrixAbsDef g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem cont_matrix_abs_mem_lem : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ matrixAbsDef g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact matrix_linear_eventually_of_cont_matrix_lem hc.continuousAt (fun y => matrix_linear_prop_of_matrix_lem_32 _) hx

private theorem matrix_linear_prop_of_matrix_lem_50 {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, Siegel (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [matrix_linear_eventually_of_cont_matrix_lem hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem matrix_linear_eq_of_matrix_lem_616 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have linear_recurrence_eq_lem_486 := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have linear_recurrence_eq_lem_500 := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have linear_recurrence_eq_lem_320 := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have linear_recurrence_eq_lem_844 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  refine ⟨add_neg_eq_zero.1 linear_recurrence_eq_lem_486, ?_, ?_, add_neg_eq_zero.1 linear_recurrence_eq_lem_844⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact linear_recurrence_eq_lem_500
  · rw [sub_eq_add_neg]
    exact linear_recurrence_eq_lem_320

private theorem matrix_linear_eq_of_matrix_det_lem_60 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (matrixMatrixDef_46 γ τ).det) (hQ' : IsUnit (matrixMatrixDef_46 γ τ').det)
    (hs : (matrixMatrixDef_50 γ τ').IsSymm) :
    matrixMatrixDef_50 γ τ' - matrixMatrixDef_50 γ τ =
      ((matrixMatrixDef_46 γ τ')⁻¹)ᵀ * (τ' - τ) * (matrixMatrixDef_46 γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := matrix_linear_eq_of_matrix_lem_616 hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_step_hyp_19510 : matrixMatrixDef_46 γ τ = C * τ + D := rfl
  have h_step_hyp_47028 : matrixMatrixDef_46 γ τ' = C * τ' + D := rfl
  have h_tot_deg_le_hyp_6 : matrixMatrixDef_42 γ τ = A * τ + B := rfl
  have h_dvd_hyp_80 : matrixMatrixDef_42 γ τ' = A * τ' + B := rfl
  unfold matrixMatrixDef_50 at hs ⊢
  set Q := matrixMatrixDef_46 γ τ
  set Q' := matrixMatrixDef_46 γ τ'
  set N := matrixMatrixDef_42 γ τ
  set N' := matrixMatrixDef_42 γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have h_step_hyp_2524 : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, h_step_hyp_2524, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, h_step_hyp_19510, h_step_hyp_47028, h_dvd_hyp_80, h_tot_deg_le_hyp_6, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have matrix_linear_le_lem_238 : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, matrix_linear_le_lem_238, h4, sub_self]
    simp [sub_eq_add_neg]
  have h_det_hyp_44 : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ h_det_hyp_44,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem matrix_has_deriv_eq_of_det_lem {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (matrixMatrixDef_46 γ τ).det)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (matrixMatrixDef_46 γ (τ + t • X)).det ∧
      (matrixMatrixDef_50 γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (matrixMatrixDef_50 γ (τ + t • X)))
      (Matrix.of.symm (((matrixMatrixDef_46 γ τ)⁻¹)ᵀ * X * (matrixMatrixDef_46 γ τ)⁻¹))
      0 := by
  set Q := matrixMatrixDef_46 γ τ
  have h_step_hyp_49996 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (matrixMatrixDef_50 γ (τ + t • X))) 0 t =
        Matrix.of.symm (((matrixMatrixDef_46 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds matrix_linear_eq_of_mvpoly_poly_lem_12, self_mem_nhdsWithin]
      with t ht matrix_linear_exists_lem_1318
    have hsub := matrix_linear_eq_of_matrix_det_lem_60 hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (matrixMatrixDef_50 γ (τ + t • X) - matrixMatrixDef_50 γ τ) =
      ((matrixMatrixDef_46 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 matrix_linear_exists_lem_1318)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((matrixMatrixDef_46 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (h_step_hyp_49996.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => matrixMatrixDef_46 γ (τ + t • X) := by
    unfold matrixMatrixDef_46
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixMatrixDef_46 γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((matrixMatrixDef_46 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => matrixMatrixDef_46 γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def diffMatrixDef_2 (M : ℕ) (c : CoreArithmeticNs3768 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  matrixDef_668 M (Matrix.of x) c

private theorem diff_matrix_prop_lem_2 (h_step_hyp_4060 : IsMvpolyPolyDiffOnMemPred)
    (h_step_hyp_12012 : IsMatrixMemPred12) {M : ℕ} (c : CoreArithmeticNs3768 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : DifferentiableAt ℂ (diffMatrixDef_2 M c) (Matrix.of.symm τ) := by
  have h_eq_hyp_9734 : diffMatrixDef_2 M c = fun x => mvpolyPolyDef_1416 M 1 (Matrix.of x) c :=
    funext fun x => (h_step_hyp_12012 g M _ c).1
  rw [h_eq_hyp_9734]
  exact ((h_step_hyp_4060 g M 1 c).2.2.1).differentiableAt
    (cont_matrix_abs_mem_lem.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ matrixAbsDef g from
      matrix_linear_mem_of_matrix_lem_2 hτ))

private theorem has_deriv_deriv_eq_of_diff_lem_6 {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem core_arithmetic_eq_lem_19788 (h_step_hyp_4060 : IsMvpolyPolyDiffOnMemPred) (h_step_hyp_12012 : IsMatrixMemPred12)
    {M : ℕ} (c : CoreArithmeticNs3768 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (p : matrixDef_580 g) :
    matrixDef_464 M τ c p = fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm τ)
        (Matrix.of.symm (matrixDef_632 p)) / (2 * Real.pi * I) := by
  unfold matrixDef_464
  congr 1
  exact (has_deriv_deriv_eq_of_diff_lem_6 (diff_matrix_prop_lem_2 h_step_hyp_4060 h_step_hyp_12012 c hτ) _).deriv


private theorem matrix_linear_prop_of_matrix_det_lem_92 (h_step_hyp_4060 : IsMvpolyPolyDiffOnMemPred) (h_step_hyp_12012 : IsMatrixMemPred12)
    (h_step_hyp_19088 : IsMatrixDetMemPred8) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M} {ζ : CoreArithmeticNs3768 g M → ℂ}
    (absDef_164 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
        ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (hX : X.IsSymm)
    (c c₀ : CoreArithmeticNs3768 g M) :
    fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm (matrixMatrixDef_50 γ τ))
          (Matrix.of.symm (((matrixMatrixDef_46 γ τ)⁻¹)ᵀ * X * (matrixMatrixDef_46 γ τ)⁻¹)) *
        (ζ c₀ * matrixDef_668 M τ (σ c₀)) +
      matrixDef_668 M (matrixMatrixDef_50 γ τ) c *
        (ζ c₀ * fderiv ℂ (diffMatrixDef_2 M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (diffMatrixDef_2 M c₀) (Matrix.of.symm (matrixMatrixDef_50 γ τ))
          (Matrix.of.symm (((matrixMatrixDef_46 γ τ)⁻¹)ᵀ * X * (matrixMatrixDef_46 γ τ)⁻¹)) *
        (ζ c * matrixDef_668 M τ (σ c)) +
      matrixDef_668 M (matrixMatrixDef_50 γ τ) c₀ *
        (ζ c * fderiv ℂ (diffMatrixDef_2 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := matrix_linear_prop_of_matrix_lem_50 hτ hX
  have h_mem_hyp_2336 := matrix_has_deriv_eq_of_det_lem hγ hX hτ.1 (h_step_hyp_19088 g γ hγ τ hτ).1
    (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht => ⟨(h_step_hyp_19088 g γ hγ _ ht).1, (h_step_hyp_19088 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => diffMatrixDef_2 M c (Matrix.of.symm (matrixMatrixDef_50 γ (τ + t • X))))
      (fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm (matrixMatrixDef_50 γ τ))
        (Matrix.of.symm (((matrixMatrixDef_46 γ τ)⁻¹)ᵀ * X * (matrixMatrixDef_46 γ τ)⁻¹)))
      0 := by
    intro c
    have hd := diff_matrix_prop_lem_2 h_step_hyp_4060 h_step_hyp_12012 c (h_step_hyp_19088 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (diffMatrixDef_2 M c)
        (fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm (matrixMatrixDef_50 γ τ)))
        (Matrix.of.symm (matrixMatrixDef_50 γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) h_mem_hyp_2336
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => diffMatrixDef_2 M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => has_deriv_deriv_eq_of_diff_lem_6 (diff_matrix_prop_lem_2 h_step_hyp_4060 h_step_hyp_12012 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => diffMatrixDef_2 M c (Matrix.of.symm (matrixMatrixDef_50 γ (τ + t • X))) *
        (ζ c₀ * diffMatrixDef_2 M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => diffMatrixDef_2 M c₀ (Matrix.of.symm (matrixMatrixDef_50 γ (τ + t • X))) *
        (ζ c * diffMatrixDef_2 M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with t ht
    obtain ⟨h', -, h_step_hyp_27092⟩ := absDef_164 _ ht
    change matrixDef_668 M (matrixMatrixDef_50 γ (τ + t • X)) c *
        (ζ c₀ * matrixDef_668 M (τ + t • X) (σ c₀)) =
      matrixDef_668 M (matrixMatrixDef_50 γ (τ + t • X)) c₀ *
        (ζ c * matrixDef_668 M (τ + t • X) (σ c))
    rw [h_step_hyp_27092, h_step_hyp_27092]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [diffMatrixDef_2] using this

private theorem matrix_linear_prop_of_matrix_det_lem_64 (h_step_hyp_4060 : IsMvpolyPolyDiffOnMemPred) (h_step_hyp_12012 : IsMatrixMemPred12)
    (h_step_hyp_19088 : IsMatrixDetMemPred8) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M} {ζ : CoreArithmeticNs3768 g M → ℂ}
    (prop_fld_972 : ∀ c, ζ c ≠ 0)
    (absDef_164 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
        ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {c₁ : CoreArithmeticNs3768 g M}
    (hc₁ : matrixDef_668 M τ c₁ ≠ 0) {h : ℂ} (h_log_height_hyp : h ^ 2 = (matrixMatrixDef_46 γ τ).det)
    (hθ : ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c))
    (f : Frame g M) :
    matrixDetMatrixDef_8 M (matrixMatrixDef_50 γ τ) f =
      h ^ abelianHeightsDef_282 g * (∏ s, ζ (f s)) * matrixDetMatrixDef_8 M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (matrixMatrixDef_46 γ τ).det := (h_step_hyp_19088 g γ hγ τ hτ).1
  have h_step_hyp_17702 : Siegel (matrixMatrixDef_50 γ τ) := (h_step_hyp_19088 g γ hγ τ hτ).2.1
  have h_step_hyp_44424 : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * matrixDef_668 M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (prop_fld_972 _) (by rwa [h_step_hyp_44424])
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q, Q = matrixMatrixDef_46 γ τ := ⟨_, rfl⟩
  rw [← h_step_hyp_55996] at hQ h_log_height_hyp
  let a : matrixDef_580 g → ℂ := fun p =>
    (fderiv ℂ (diffMatrixDef_2 M (σ.symm c₁)) (Matrix.of.symm (matrixMatrixDef_50 γ τ))
        (Matrix.of.symm (matrixDef_632 p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (diffMatrixDef_2 M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixDef_632 p * Q))) /
      (ζ (σ.symm c₁) * matrixDef_668 M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (diffMatrixDef_2 M c) (Matrix.of.symm (matrixMatrixDef_50 γ τ))
      (Matrix.of.symm (matrixDef_632 p)) =
      ζ c * (h * ∑ q, matrixMatrixDef_82 Q q p *
          fderiv ℂ (diffMatrixDef_2 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (matrixDef_632 q)) +
        matrixDef_668 M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * matrixDef_632 p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (matrix_eq_lem_2902 p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * matrixDef_632 p * Q) * Q⁻¹ = matrixDef_632 p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * matrixDef_632 p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * matrixDef_632 p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = matrixDef_632 p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := matrix_linear_prop_of_matrix_det_lem_92 h_step_hyp_4060 h_step_hyp_12012 h_step_hyp_19088 hγ absDef_164 hτ hXs c (σ.symm c₁)
    rw [← h_step_hyp_55996, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * matrixDef_632 p * Q) =
        ∑ q, matrixMatrixDef_82 Q q p • Matrix.of.symm (matrixDef_632 q) := by
      conv_lhs => rw [← polynomial_rings_eq_of_matrix_sum_lem hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (diffMatrixDef_2 M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixDef_632 p * Q)) = ∑ q, matrixMatrixDef_82 Q q p *
          fderiv ℂ (diffMatrixDef_2 M c') (Matrix.of.symm τ) (Matrix.of.symm (matrixDef_632 q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := prop_fld_972 _
    have ht : matrixDef_668 M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [h_step_hyp_44424]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ :=
    Matrix.of fun s t => t.elim (matrixDef_668 M τ (σ (f s)))
      fun q => matrixDef_464 M τ (σ (f s)) q
  let T : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * matrixMatrixDef_82 Q q p
  have matrix_eq_zero_lem_168 : (Matrix.of fun s t : Option (matrixDef_580 g) =>
      t.elim (matrixDef_668 M (matrixMatrixDef_50 γ τ) (f s))
        fun p => matrixDef_464 M (matrixMatrixDef_50 γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, core_arithmetic_eq_lem_19788 h_step_hyp_4060 h_step_hyp_12012 _ h_step_hyp_17702,
        core_arithmetic_eq_lem_19788 h_step_hyp_4060 h_step_hyp_12012 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (diffMatrixDef_2 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixDef_632 i)) / (2 * Real.pi * I) * (h * matrixMatrixDef_82 Q i p) =
          h * (∑ q, matrixMatrixDef_82 Q q p * fderiv ℂ (diffMatrixDef_2 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixDef_632 q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (matrixDef_580 g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (matrixDef_580 g)) T]
    have h_eq_hyp_4536 : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (matrixDef_580 g))
        (Equiv.optionEquivSumPUnit.{0, 0} (matrixDef_580 g)) T =
        Matrix.fromBlocks (h • matrixMatrixDef_82 Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [h_eq_hyp_4536, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, det_eq_of_matrix_lem_158]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (matrixDef_580 g) =>
      t.elim (matrixDef_668 M (matrixMatrixDef_50 γ τ) (f s))
        fun p => matrixDef_464 M (matrixMatrixDef_50 γ τ) (f s) p).det = _ * _ * W.det
  rw [matrix_eq_zero_lem_168, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← h_log_height_hyp, card_eq_lem_556,
    abelianHeightsDef_282]
  ring

theorem matrix_linear_eq_lem_356 : IsWittSubspaceEqPred840 := by
  intro h_step_hyp_50462 h_step_hyp_4060 h_step_hyp_12012 h_step_hyp_19088 h_step_hyp_28710 g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, absDef_164⟩ := h_step_hyp_50462 g M h2 hM γ hγ
  have prop_fld_972 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, h_log_height_hyp, hθ⟩ := absDef_164 τ hτ
  obtain ⟨c₁, hc₁⟩ := h_step_hyp_28710 g M h2 hM τ hτ
  exact ⟨h, h_log_height_hyp, hθ, matrix_linear_prop_of_matrix_det_lem_64 h_step_hyp_4060 h_step_hyp_12012 h_step_hyp_19088 hγ prop_fld_972 absDef_164 hτ hc₁ h_log_height_hyp hθ⟩

end Arithmetic2.AbelianHeights
