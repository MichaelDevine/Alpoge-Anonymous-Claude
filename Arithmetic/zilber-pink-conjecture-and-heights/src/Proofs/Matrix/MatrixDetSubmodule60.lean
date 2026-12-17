import Proofs.MvPolynomial.MvpolyMatrixDetDefs3
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_6671.aux_sym_298
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

private lemma matrix_det_of_complex_lem_2 {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have h_step_5195 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have h_step_46113 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [h_step_5195, h_step_46113, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma eq_of_matrix_complex_lem_203 {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma matrix_sum_eq_of_linear_map_lem {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma complex_eq_lem_317 {g : AuxStruct92} (γ : aux_sym_5458 g) : aux_sym_2041 ℂ γ * aux_sym_2041 ℂ γ⁻¹ = 1 := by
  have h1 : g.ρ γ * g.ρ γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [aux_sym_2041]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem aux_lem_14441 : aux_decl_861 := by
  unfold aux_decl_861 AuxNs475 complexDef_221
  intro aux_sym_8118 aux_sym_9118 g m d _ _ U v1 C h S Γ 𝔥 s aux_sym_7426 aux_sym_6643 hcov hpre hΓ h_step_54887 hs hgm h0 aux_sym_398 γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : AuxNs196 g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (auxDef_13176 ℂ γ b - b) = 0
  let aux_sym_2678 : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) → AuxNs196 g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let aux_sym_9930 : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) → AuxNs196 g ℂ := fun p =>
    aux_sym_2678 p * (C.aux_sym_5986 p.2.1).adjugate * b * C.aux_sym_5986 p.2.1 * (aux_sym_2678 p).adjugate -
      ((aux_sym_2678 p).det * (C.aux_sym_5986 p.2.1).det) • b
  let F : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) → ℂ := fun p => ℓ (aux_sym_9930 p)
  have h_step_5792 : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, aux_sym_6395⟩ := aux_sym_8118 ℂ (aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g)) {p}
    have hE : matrixDef_329 ℂ aux_sym_2678 {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_8611 g × aux_sym_8611 g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : matrixDef_329 ℂ (fun q : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) => C.aux_sym_5986 q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (complexDef_360 g) (aux_sym_8611 g × aux_sym_8611 g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (AuxNs473 g (aux_sym_8611 g × aux_sym_8611 g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) => r.2.1)
        (C.complex_fld_14 i j q.2.1 (h_step_54887 q hp)) hpr
    have hbc : matrixDef_329 ℂ (fun _ : aux_sym_953 g d (aux_sym_8611 g × aux_sym_8611 g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨h_step_48714, h_step_55280, -⟩ := aux_sym_6395 _ aux_sym_2678 hE
    obtain ⟨h_step_52140, h_step_43172, -⟩ := aux_sym_6395 _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE h_step_43172).1 hbc).1
      hG).1 h_step_55280).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => aux_sym_9930 q i j) p := fun i j => by
      simp only [aux_sym_9930, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((h_step_48714 p rfl).mul (h_step_52140 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, aux_sym_9930 q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => matrix_sum_eq_of_linear_map_lem ℓ (aux_sym_9930 q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → AuxNs473 g (aux_sym_8611 g × aux_sym_8611 g) := fun w => (s w, fun e => aux_sym_7426 w e.1 e.2)
  have hσ : ContinuousAt σ aux_sym_6643 :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 aux_sym_6643 rfl).continuousAt)
  have h_step_40370 : ∀ w, aux_sym_2678 (w, σ w) = aux_sym_7426 w := fun w => by ext i j; rfl
  have h_step_6366 : ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [aux_sym_398] with w ⟨h_step_53232, h_step_16462, hc⟩
    refine ⟨h_step_53232, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) h_step_16462
    have h_step_35676 := hc.1
    have hX : (aux_sym_7426 w).det ≠ 0 := by
      rw [Matrix.det_mul] at h_step_35676
      exact left_ne_zero_of_mul h_step_35676
    have h_step_21911 : IsUnit (C.aux_sym_5986 (s w)).det := isUnit_iff_ne_zero.mpr hY
    have h_step_45997 : IsUnit (aux_sym_7426 w).det := isUnit_iff_ne_zero.mpr hX
    have h_step_4121 : (C.G (s w))⁻¹ = C.μ (s w) • (C.aux_sym_5986 (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [AuxNs4271.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ h_step_21911])
    have hconj : aux_sym_7426 w * (C.G (s w))⁻¹ * b * (aux_sym_7426 w * (C.G (s w))⁻¹)⁻¹ =
        aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹ * b * (C.aux_sym_5986 (s w) * (aux_sym_7426 w)⁻¹) := by
      rw [h_step_4121, Matrix.mul_smul]
      refine eq_of_matrix_complex_lem_203 _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h_step_21911, Matrix.mul_nonsing_inv _ h_step_45997]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, aux_sym_9930, h_step_40370]
    rw [matrix_det_of_complex_lem_2 _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have aux_sym_6647 := aux_sym_9118 g d (aux_sym_8611 g × aux_sym_8611 g) h S Γ hcov hpre F h_step_5792 ⟨aux_sym_6643, σ, hσ, h_step_6366⟩
  obtain ⟨hp0, h_step_30850, hc0⟩ := aux_sym_398.self_of_nhds
  have h_step_10321 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.aux_sym_940 γ⁻¹ h_step_10321 (aux_sym_6643, σ aux_sym_6643) hp0
  have h_step_11503 := aux_sym_6647 _ hq
  obtain ⟨κ, hκ, h_step_6257⟩ := C.aux_sym_2144 γ⁻¹ (hΓ h_step_10321) (s aux_sym_6643) (h_step_54887 _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s aux_sym_6643) h_step_30850
  set A := C.aux_sym_5986 (s aux_sym_6643) with h_step_53407
  have h_step_1139 : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : aux_sym_2041 ℂ γ⁻¹ * aux_sym_2041 ℂ γ = 1 := by
    simpa using complex_eq_lem_317 γ⁻¹
  have hX : (aux_sym_7426 aux_sym_6643).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have h_step_13012 : (aux_sym_2041 ℂ γ⁻¹).det ≠ 0 := by
    intro h_step_51736
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, h_step_51736, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (aux_sym_2041 ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero h_step_13012 hA)
  have hXe : aux_sym_7426 aux_sym_6643 = (C.μ (s aux_sym_6643))⁻¹ • A := h0
  have h_step_13152 : (aux_sym_7426 aux_sym_6643)⁻¹ = C.μ (s aux_sym_6643) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ h_step_1139])
  have h_step_41747 : (κ • (aux_sym_2041 ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * aux_sym_2041 ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h_step_1139, hPi])
  have hXY : aux_sym_7426 aux_sym_6643 * (κ • (aux_sym_2041 ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s aux_sym_6643))⁻¹ * κ⁻¹) • aux_sym_2041 ℂ γ := by
    rw [h_step_41747, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ h_step_1139]
  have hYX : κ • (aux_sym_2041 ℂ γ⁻¹ * A) * (aux_sym_7426 aux_sym_6643)⁻¹ = (κ * C.μ (s aux_sym_6643)) • aux_sym_2041 ℂ γ⁻¹ := by
    rw [h_step_13152, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ h_step_1139]
  simp only [F, aux_sym_9930, aux_sym_5466] at h_step_11503
  rw [show aux_sym_2678 (aux_sym_6643, auxDef_2809 γ⁻¹ (σ aux_sym_6643).1, (σ aux_sym_6643).2) = aux_sym_7426 aux_sym_6643 from by ext i j; rfl,
    show (σ aux_sym_6643).1 = s aux_sym_6643 from rfl, h_step_6257, matrix_det_of_complex_lem_2 _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at h_step_11503
  have hconj : ((C.μ (s aux_sym_6643))⁻¹ * κ⁻¹) • aux_sym_2041 ℂ γ * b * ((κ * C.μ (s aux_sym_6643)) • aux_sym_2041 ℂ γ⁻¹) =
      auxDef_13176 ℂ γ b := by
    simp only [auxDef_13176, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s aux_sym_6643) * ((C.μ (s aux_sym_6643))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at h_step_11503
  exact (mul_eq_zero.mp h_step_11503).resolve_left (mul_ne_zero hX hY)

end aux_sym_6671.aux_sym_298
