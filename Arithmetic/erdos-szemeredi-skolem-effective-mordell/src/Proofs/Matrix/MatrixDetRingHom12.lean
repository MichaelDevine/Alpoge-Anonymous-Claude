module
public import Proofs.MvPolynomial.MvpolyMatrixDet32
public import Proofs.Matrix.MatrixDetComplex38

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem eventually_nhds_of_matrix_lem_2 {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, h_step_48149⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using h_step_48149 hu0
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

private theorem complex_of_matrix_lem_15 (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem mem_of_matrix_complex_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs1421 τ) :
    τ ∈ matrixComplexDef_18 g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem matrix_complex_mem_lem_4 : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ matrixComplexDef_18 g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact eventually_nhds_of_matrix_lem_2 hc.continuousAt (fun y => complex_of_matrix_lem_15 _) hx

private theorem complex_eventually_of_matrix_lem_2 {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, AuxNs1421 (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [eventually_nhds_of_matrix_lem_2 hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem of_matrix_lem_174 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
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
  have aux_sym_5336 := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have aux_sym_5555 := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have aux_sym_3657 := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have aux_sym_9236 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
  refine ⟨add_neg_eq_zero.1 aux_sym_5336, ?_, ?_, add_neg_eq_zero.1 aux_sym_9236⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact aux_sym_5555
  · rw [sub_eq_add_neg]
    exact aux_sym_3657

private theorem of_matrix_det_lem_26 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (matrixComplexDef_19 γ τ).det) (hQ' : IsUnit (matrixComplexDef_19 γ τ').det)
    (hs : (matrixComplexDef_22 γ τ').IsSymm) :
    matrixComplexDef_22 γ τ' - matrixComplexDef_22 γ τ =
      ((matrixComplexDef_19 γ τ')⁻¹)ᵀ * (τ' - τ) * (matrixComplexDef_19 γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := of_matrix_lem_174 hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have h_step_17269 : matrixComplexDef_19 γ τ = C * τ + D := rfl
  have h_step_41556 : matrixComplexDef_19 γ τ' = C * τ' + D := rfl
  have h_step_3918 : matrixComplexDef_17 γ τ = A * τ + B := rfl
  have h_step_17518 : matrixComplexDef_17 γ τ' = A * τ' + B := rfl
  unfold matrixComplexDef_22 at hs ⊢
  set Q := matrixComplexDef_19 γ τ
  set Q' := matrixComplexDef_19 γ τ'
  set N := matrixComplexDef_17 γ τ
  set N' := matrixComplexDef_17 γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have h_step_2166 : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, h_step_2166, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, h_step_17269, h_step_41556, h_step_17518, h_step_3918, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have aux_sym_1252 : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, aux_sym_1252, h4, sub_self]
    simp [sub_eq_add_neg]
  have h_step_19643 : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ h_step_19643,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem matrix_complex_of_det_lem_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (matrixComplexDef_19 γ τ).det)
    (aux_sym_398 : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (matrixComplexDef_19 γ (τ + t • X)).det ∧
      (matrixComplexDef_22 γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (matrixComplexDef_22 γ (τ + t • X)))
      (Matrix.of.symm (((matrixComplexDef_19 γ τ)⁻¹)ᵀ * X * (matrixComplexDef_19 γ τ)⁻¹))
      0 := by
  set Q := matrixComplexDef_19 γ τ
  have h_step_44231 : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (matrixComplexDef_22 γ (τ + t • X))) 0 t =
        Matrix.of.symm (((matrixComplexDef_19 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds aux_sym_398, self_mem_nhdsWithin]
      with t ht aux_sym_9449
    have hsub := of_matrix_det_lem_26 hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (matrixComplexDef_22 γ (τ + t • X) - matrixComplexDef_22 γ τ) =
      ((matrixComplexDef_19 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 aux_sym_9449)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((matrixComplexDef_19 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (h_step_44231.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => matrixComplexDef_19 γ (τ + t • X) := by
    unfold matrixComplexDef_19
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixComplexDef_19 γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((matrixComplexDef_19 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => matrixComplexDef_19 γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def matrixComplexDef_168 (M : ℕ) (c : aux_sym_10374 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  matrixComplexDef_138 M (Matrix.of x) c

private theorem matrix_complex_lem_29 (h_step_3579 : mvpolyMatrixComplexDef_2)
    (h_step_10585 : matrixComplexDef_187) {M : ℕ} (c : aux_sym_10374 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : DifferentiableAt ℂ (matrixComplexDef_168 M c) (Matrix.of.symm τ) := by
  have h_step_55675 : matrixComplexDef_168 M c = fun x => mvpolyMatrixComplexDef_55 M 1 (Matrix.of x) c :=
    funext fun x => (h_step_10585 g M _ c).1
  rw [h_step_55675]
  exact ((h_step_3579 g M 1 c).2.2.1).differentiableAt
    (matrix_complex_mem_lem_4.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ matrixComplexDef_18 g from
      mem_of_matrix_complex_lem_2 hτ))

private theorem deriv_of_complex_lem_21 {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem aux_lem_25661 (h_step_3579 : mvpolyMatrixComplexDef_2) (h_step_10585 : matrixComplexDef_187)
    {M : ℕ} (c : aux_sym_10374 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (p : auxDef_8359 g) :
    matrixComplexDerivDef_16 M τ c p = fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm τ)
        (Matrix.of.symm (matrixComplexDef_129 p)) / (2 * Real.pi * I) := by
  unfold matrixComplexDerivDef_16
  congr 1
  exact (deriv_of_complex_lem_21 (matrix_complex_lem_29 h_step_3579 h_step_10585 c hτ) _).deriv


private theorem matrix_complex_of_det_lem_6 (h_step_3579 : mvpolyMatrixComplexDef_2) (h_step_10585 : matrixComplexDef_187)
    (h_step_16885 : matrixDetComplexDef_61) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M} {ζ : aux_sym_10374 g M → ℂ}
    (aux_sym_3024 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ h : ℂ,
      h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
        ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (hX : X.IsSymm)
    (c c₀ : aux_sym_10374 g M) :
    fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm (matrixComplexDef_22 γ τ))
          (Matrix.of.symm (((matrixComplexDef_19 γ τ)⁻¹)ᵀ * X * (matrixComplexDef_19 γ τ)⁻¹)) *
        (ζ c₀ * matrixComplexDef_138 M τ (σ c₀)) +
      matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c *
        (ζ c₀ * fderiv ℂ (matrixComplexDef_168 M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (matrixComplexDef_168 M c₀) (Matrix.of.symm (matrixComplexDef_22 γ τ))
          (Matrix.of.symm (((matrixComplexDef_19 γ τ)⁻¹)ᵀ * X * (matrixComplexDef_19 γ τ)⁻¹)) *
        (ζ c * matrixComplexDef_138 M τ (σ c)) +
      matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c₀ *
        (ζ c * fderiv ℂ (matrixComplexDef_168 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have aux_sym_398 := complex_eventually_of_matrix_lem_2 hτ hX
  have h_step_30410 := matrix_complex_of_det_lem_2 hγ hX hτ.1 (h_step_16885 g γ hγ τ hτ).1
    (aux_sym_398.mono fun t ht => ⟨(h_step_16885 g γ hγ _ ht).1, (h_step_16885 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => matrixComplexDef_168 M c (Matrix.of.symm (matrixComplexDef_22 γ (τ + t • X))))
      (fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm (matrixComplexDef_22 γ τ))
        (Matrix.of.symm (((matrixComplexDef_19 γ τ)⁻¹)ᵀ * X * (matrixComplexDef_19 γ τ)⁻¹)))
      0 := by
    intro c
    have hd := matrix_complex_lem_29 h_step_3579 h_step_10585 c (h_step_16885 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (matrixComplexDef_168 M c)
        (fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm (matrixComplexDef_22 γ τ)))
        (Matrix.of.symm (matrixComplexDef_22 γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) h_step_30410
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => matrixComplexDef_168 M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => deriv_of_complex_lem_21 (matrix_complex_lem_29 h_step_3579 h_step_10585 c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => matrixComplexDef_168 M c (Matrix.of.symm (matrixComplexDef_22 γ (τ + t • X))) *
        (ζ c₀ * matrixComplexDef_168 M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => matrixComplexDef_168 M c₀ (Matrix.of.symm (matrixComplexDef_22 γ (τ + t • X))) *
        (ζ c * matrixComplexDef_168 M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [aux_sym_398] with t ht
    obtain ⟨h', -, h_step_23956⟩ := aux_sym_3024 _ ht
    change matrixComplexDef_138 M (matrixComplexDef_22 γ (τ + t • X)) c *
        (ζ c₀ * matrixComplexDef_138 M (τ + t • X) (σ c₀)) =
      matrixComplexDef_138 M (matrixComplexDef_22 γ (τ + t • X)) c₀ *
        (ζ c * matrixComplexDef_138 M (τ + t • X) (σ c))
    rw [h_step_23956, h_step_23956]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [matrixComplexDef_168] using this

private theorem prod_of_matrix_det_lem (h_step_3579 : mvpolyMatrixComplexDef_2) (h_step_10585 : matrixComplexDef_187)
    (h_step_16885 : matrixDetComplexDef_61) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M} {ζ : aux_sym_10374 g M → ℂ}
    (aux_sym_4691 : ∀ c, ζ c ≠ 0)
    (aux_sym_3024 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ h : ℂ,
      h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
        ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {c₁ : aux_sym_10374 g M}
    (hc₁ : matrixComplexDef_138 M τ c₁ ≠ 0) {h : ℂ} (h_step_269 : h ^ 2 = (matrixComplexDef_19 γ τ).det)
    (hθ : ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c))
    (f : Frame g M) :
    auxDef_8630 M (matrixComplexDef_22 γ τ) f =
      h ^ auxDef_4242 g * (∏ s, ζ (f s)) * auxDef_8630 M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (matrixComplexDef_19 γ τ).det := (h_step_16885 g γ hγ τ hτ).1
  have h_step_15608 : AuxNs1421 (matrixComplexDef_22 γ τ) := (h_step_16885 g γ hγ τ hτ).2.1
  have h_step_39239 : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * matrixComplexDef_138 M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (aux_sym_4691 _) (by rwa [h_step_39239])
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, Q = matrixComplexDef_19 γ τ := ⟨_, rfl⟩
  rw [← h_step_49587] at hQ h_step_269
  let a : auxDef_8359 g → ℂ := fun p =>
    (fderiv ℂ (matrixComplexDef_168 M (σ.symm c₁)) (Matrix.of.symm (matrixComplexDef_22 γ τ))
        (Matrix.of.symm (matrixComplexDef_129 p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (matrixComplexDef_168 M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixComplexDef_129 p * Q))) /
      (ζ (σ.symm c₁) * matrixComplexDef_138 M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (matrixComplexDef_168 M c) (Matrix.of.symm (matrixComplexDef_22 γ τ))
      (Matrix.of.symm (matrixComplexDef_129 p)) =
      ζ c * (h * ∑ q, matrixComplexDef_37 Q q p *
          fderiv ℂ (matrixComplexDef_168 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (matrixComplexDef_129 q)) +
        matrixComplexDef_138 M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * matrixComplexDef_129 p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (aux_lem_32004 p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * matrixComplexDef_129 p * Q) * Q⁻¹ = matrixComplexDef_129 p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * matrixComplexDef_129 p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * matrixComplexDef_129 p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = matrixComplexDef_129 p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := matrix_complex_of_det_lem_6 h_step_3579 h_step_10585 h_step_16885 hγ aux_sym_3024 hτ hXs c (σ.symm c₁)
    rw [← h_step_49587, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * matrixComplexDef_129 p * Q) =
        ∑ q, matrixComplexDef_37 Q q p • Matrix.of.symm (matrixComplexDef_129 q) := by
      conv_lhs => rw [← sum_eq_of_matrix_complex_lem_10 hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (matrixComplexDef_168 M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixComplexDef_129 p * Q)) = ∑ q, matrixComplexDef_37 Q q p *
          fderiv ℂ (matrixComplexDef_168 M c') (Matrix.of.symm τ) (Matrix.of.symm (matrixComplexDef_129 q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := aux_sym_4691 _
    have ht : matrixComplexDef_138 M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [h_step_39239]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ :=
    Matrix.of fun s t => t.elim (matrixComplexDef_138 M τ (σ (f s)))
      fun q => matrixComplexDerivDef_16 M τ (σ (f s)) q
  let T : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * matrixComplexDef_37 Q q p
  have aux_sym_5952 : (Matrix.of fun s t : Option (auxDef_8359 g) =>
      t.elim (matrixComplexDef_138 M (matrixComplexDef_22 γ τ) (f s))
        fun p => matrixComplexDerivDef_16 M (matrixComplexDef_22 γ τ) (f s) p) =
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
        Option.elim_none, Option.elim_some, aux_lem_25661 h_step_3579 h_step_10585 _ h_step_15608,
        aux_lem_25661 h_step_3579 h_step_10585 _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (matrixComplexDef_168 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixComplexDef_129 i)) / (2 * Real.pi * I) * (h * matrixComplexDef_37 Q i p) =
          h * (∑ q, matrixComplexDef_37 Q q p * fderiv ℂ (matrixComplexDef_168 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixComplexDef_129 q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (auxDef_8359 g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (auxDef_8359 g)) T]
    have h_step_26231 : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (auxDef_8359 g))
        (Equiv.optionEquivSumPUnit.{0, 0} (auxDef_8359 g)) T =
        Matrix.fromBlocks (h • matrixComplexDef_37 Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [h_step_26231, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, det_eq_of_matrix_complex_lem_13]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (auxDef_8359 g) =>
      t.elim (matrixComplexDef_138 M (matrixComplexDef_22 γ τ) (f s))
        fun p => matrixComplexDerivDef_16 M (matrixComplexDef_22 γ τ) (f s) p).det = _ * _ * W.det
  rw [aux_sym_5952, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← h_step_269, card_eq_lem_173,
    auxDef_4242]
  ring

theorem aux_lem_829 : auxDef_7307 := by
  intro h_step_44657 h_step_3579 h_step_10585 h_step_16885 h_step_25364 g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, aux_sym_3024⟩ := h_step_44657 g M h2 hM γ hγ
  have aux_sym_4691 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, h_step_269, hθ⟩ := aux_sym_3024 τ hτ
  obtain ⟨c₁, hc₁⟩ := h_step_25364 g M h2 hM τ hτ
  exact ⟨h, h_step_269, hθ, prod_of_matrix_det_lem h_step_3579 h_step_10585 h_step_16885 hγ aux_sym_4691 aux_sym_3024 hτ hc₁ h_step_269 hθ⟩

end aux_sym_5167.aux_sym_6953
