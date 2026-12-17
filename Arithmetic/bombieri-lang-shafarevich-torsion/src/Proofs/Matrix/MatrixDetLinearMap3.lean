module
public import Proofs.Matrix.MatrixDetComplex31
public import Proofs.Matrix.MatrixComplexExp
public import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g M : ℕ}

private def matrixComplexDerivDef_31 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (aux_sym_3667 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => aux_sym_3667 M τ w (I s)) z (Pi.single j 1)

private def matrixDef_324 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma det_eq_lem_24 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (matrixDef_324 a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : matrixDef_324 a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [matrixDef_324, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma matrix_linear_map_of_complex_lem (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma det_eq_of_matrix_complex_lem {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (hτ' : AuxNs1421 τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, aux_sym_3667 M τ' (A *ᵥ z + b) c = u z * aux_sym_3667 M τ z c)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    matrixDetComplexDef_71 M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * matrixDetComplexDef_71 M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, AuxNs1421 σ → ∀ c : aux_sym_10374 g M,
      Differentiable ℂ fun w => aux_sym_3667 M σ w c :=
    fun hσ c => MeasurableMeasureNs59.complex_deriv_lem_25 hσ.2 c
  have hL : ∀ (c : aux_sym_10374 g M) (j : Fin g),
      fderiv ℂ (fun z => aux_sym_3667 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => aux_sym_3667 M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (matrix_linear_map_of_complex_lem A b z₀)
    have h1 : HasFDerivAt (fun z => aux_sym_3667 M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have aux_sym_6589 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [aux_sym_6589, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : aux_sym_10374 g M) (j : Fin g),
      fderiv ℂ (fun z => aux_sym_3667 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => aux_sym_3667 M τ w c) z₀ (Pi.single j 1) +
          aux_sym_3667 M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => aux_sym_3667 M τ' (A *ᵥ z + b) c) =
        fun z => u z * aux_sym_3667 M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have h_step_47478 : matrixComplexDerivDef_31 M τ' (A *ᵥ z₀ + b) I * matrixDef_324 1 0 A =
      matrixComplexDerivDef_31 M τ z₀ I *
        matrixDef_324 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, matrixDef_324, matrixComplexDerivDef_31, hrel]
      ring
    | some j =>
      have e1 : (matrixComplexDerivDef_31 M τ' (A *ᵥ z₀ + b) I * matrixDef_324 1 0 A) s (some j) =
          fderiv ℂ (fun z => aux_sym_3667 M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, matrixDef_324, matrixComplexDerivDef_31]
      have e2 : (matrixComplexDerivDef_31 M τ z₀ I *
          matrixDef_324 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => aux_sym_3667 M τ w (I s)) z₀ (Pi.single j 1) +
            aux_sym_3667 M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, matrixDef_324, matrixComplexDerivDef_31,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det h_step_47478
  rw [det_mul, det_mul, det_eq_lem_24, det_eq_lem_24, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (matrixComplexDerivDef_31 M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (matrixComplexDerivDef_31 M τ z₀ I).det
  rw [this]
  ring

private def matrixComplexExpDef_4 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma complex_deriv_of_matrix_lem_10 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (matrixComplexExpDef_4 M τ p) := by
  unfold matrixComplexExpDef_4
  simp only [dotProduct]
  fun_prop

private lemma complex_of_matrix_lem_23 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ (z + (M : ℂ) • aux_sym_8733 τ p q) c =
      matrixComplexExpDef_4 M τ p z * aux_sym_3667 M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_6662 : (M : ℂ) • aux_sym_8733 τ p q =
      aux_sym_8733 τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [aux_sym_8733, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h_step_6662, aux_lem_31008 g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma of_matrix_lem_344 {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : AuxNs5772 (M * 2) γ) : AuxNs5772 M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem aux_lem_11444 (hB : matrixComplexDef_192)
    (hE : matrixComplexDef_118) (h_step_51950 : matrixComplexDerivDef_8) (h_step_8240 : matrixComplexContinuousDef_4)
    (h_step_43811 : matrixComplexDerivDef_30) (hInj : matrixComplexDef_117) (aux_sym_5952 : matrixComplexDef_80)
    (hT : matrixComplexDef_74) (hC : matrixComplexDef_154)
    (hV : auxDef_5155) (hS : matrixDetComplexDef_38) :
    matrixComplexOptionDef_14 := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := matrix_complex_lt_lem_2 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM aux_sym_2075 I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ aux_sym_2075
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * matrixComplexDef_138 M τ₁ c = s₂ * matrixComplexDef_138 M τ₂ c := fun c => by
    simpa [aux_sym_534, aux_sym_5297] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * aux_sym_3667 M τ₁ z₁ c = t₂ * aux_sym_3667 M τ₂ z₂ c := fun c => by
    simpa [aux_sym_534] using congrFun heq (Sum.inr c)
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have h_step_30039 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ c, matrixComplexDef_138 M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have h_step_55675 : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), AuxNs1421 τ →
      ∃ c, aux_sym_3667 M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [matrixComplexDef_77] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := h_step_30039 τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := h_step_30039 τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := h_step_55675 τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := h_step_55675 τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have h_step_19575 : matrixComplexDef_138 M τ₂ = (s₁ / s₂) • matrixComplexDef_138 M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have h_step_1732 : matrixComplexDef_166 M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, h_step_19575⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ aux_sym_2075) τ₁ τ₂ h₁ h₂ h_step_1732
  obtain ⟨ε, h_step_9407, h_step_20134⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ aux_sym_2075) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_20134 τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', h_step_44515, aux_sym_8036⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun h_step_19575 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixComplexDef_138, Pi.smul_apply, smul_eq_mul] at e₁ aux_sym_8036
    rw [h_step_9407 c c' h_step_44515]
    apply mul_right_cancel₀ aux_sym_8036
    rw [← e₁, e₂]
  obtain ⟨u, h_step_24134⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ₁) (A *ᵥ z) c =
      u z * aux_sym_3667 M τ₁ z c := by
    intro z c
    rw [hθ z c, h_step_24134]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [h_step_24134]
    simp only
    field_simp [hh 0]
  have aux_sym_6395 : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ aux_sym_2075) γ hγ
      (of_matrix_lem_344 hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at aux_sym_6395
    exact aux_sym_6395
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at aux_sym_6395
    exact zero_ne_one aux_sym_6395
  have h_step_43379 : ∀ z, u z ≠ 0 := fun z => h_step_24134 ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with h_step_1823
  have hw : A *ᵥ w = z₂ := by
    rw [h_step_1823, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have h_step_50472 : ∀ c, aux_sym_3667 M τ₁ w c = (t₁ / (t₂ * u w)) * aux_sym_3667 M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, h_step_43379 w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (h_step_43379 w)),
      funext fun c => by simpa [matrixComplexDef_77] using h_step_50472 c⟩
  have h_step_6662 : ∀ z c, aux_sym_3667 M τ₁ (1 *ᵥ z + (M : ℂ) • aux_sym_8733 τ₁ p q) c =
      matrixComplexExpDef_4 M τ₁ p z * aux_sym_3667 M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact complex_of_matrix_lem_23 h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := h_step_55675 τ₁ w h₁
    have h_step_44774 := MeasurableMeasureNs59.complex_deriv_lem_25 h₁.2 c
    have h_step_39636 := MeasurableMeasureNs59.complex_deriv_lem_25 h₂.2 c
    have aux_sym_398 : ∀ᶠ z in nhds w, aux_sym_3667 M τ₁ z c ≠ 0 :=
      (h_step_44774 w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => aux_sym_3667 M (matrixComplexDef_3 γ τ₁) (A *ᵥ z) c *
        (aux_sym_3667 M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => aux_sym_3667 M (matrixComplexDef_3 γ τ₁) (A *ᵥ z + 0) c) w :=
        (h_step_39636 _).comp w (matrix_linear_map_of_complex_lem A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((h_step_44774 w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_398] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have aux_sym_6704 := det_eq_of_matrix_complex_lem h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have aux_sym_2033 := det_eq_of_matrix_complex_lem h₁ h₁ 1 ((M : ℂ) • aux_sym_8733 τ₁ p q) _ z₁
    ((complex_deriv_of_matrix_lem_10 M τ₁ p) z₁) h_step_6662 I
  rw [add_zero, hw] at aux_sym_6704
  rw [one_mulVec, ← hpq, det_one, mul_one] at aux_sym_2033
  have ht' : t₁ = t₂ * u w * matrixComplexExpDef_4 M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := h_step_55675 τ₁ z₁ h₁
    have e := ht c
    have e2 : aux_sym_3667 M τ₁ w c = matrixComplexExpDef_4 M τ₁ p z₁ * aux_sym_3667 M τ₁ z₁ c := by
      rw [hpq]
      exact complex_of_matrix_lem_23 h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * matrixDetComplexDef_71 M (matrixComplexDef_3 γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * aux_sym_6704 - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * aux_sym_2033

end aux_sym_5167.aux_sym_6953
