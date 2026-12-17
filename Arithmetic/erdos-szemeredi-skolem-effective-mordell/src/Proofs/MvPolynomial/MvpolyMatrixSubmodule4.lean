module
public import Proofs.MvPolynomial.MvpolyMatrixDet93
public import Proofs.Matrix.MatrixSubmoduleComplex2
public import Proofs.General.AuxLemmas559
public import Proofs.Matrix.MatrixComplexContinuousLe2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def auxDef_13957 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma complex_eq_lem_160 (m : ℤ) (u : Fin g → ℤ) :
    complexDef_594 (m • u) = (m : ℂ) • complexDef_594 u := by
  ext j; simp [complexDef_594]

private lemma complex_eq_lem_276 (u v : Fin g → ℤ) :
    complexDef_594 u ⬝ᵥ complexDef_594 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [complexDef_594, dotProduct]

private lemma complex_eq_lem_33 {M : ℕ} (a : Fin g → Fin M) :
    complexDef_611 M a = (M : ℂ)⁻¹ • complexDef_594 (auxDef_13957 a) := by
  ext j; simp [complexDef_611, complexDef_594, auxDef_13957, div_eq_inv_mul]

private lemma exp_eq_of_complex_lem_9 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def matrixComplexDerivDef_13 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : aux_sym_10374 g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => aux_sym_3667 M τ x c) w (Pi.single k 1)

private def matrixComplexDef_114 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : aux_sym_10374 g M) (w : Fin g → ℂ) : ℂ :=
  aux_sym_3667 M τ w b * matrixComplexDerivDef_13 M τ k c w - aux_sym_3667 M τ w c * matrixComplexDerivDef_13 M τ k b w

private lemma eq_of_matrix_complex_lem_57 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    aux_sym_3667 M τ (w + complexDef_594 ((M : ℤ) • q)) c = aux_sym_3667 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [eq_of_matrix_complex_lem_252, eq_of_matrix_complex_lem_252, exp_of_matrix_complex_lem_5]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (auxDef_13957 c.1 ⬝ᵥ q)]
  congr 1
  rw [complex_eq_lem_33, complex_eq_lem_160, smul_dotProduct, dotProduct_smul, complex_eq_lem_276]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma complex_exp_of_matrix_lem_15 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : aux_sym_10374 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    aux_sym_3667 M τ (w + τ *ᵥ complexDef_594 ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complexDef_594 p ⬝ᵥ τ *ᵥ complexDef_594 p)) +
        ((-(2 * Real.pi * I * M)) • complexDef_594 p) ⬝ᵥ w) * aux_sym_3667 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [eq_of_matrix_complex_lem_252, eq_of_matrix_complex_lem_252,
    exp_of_matrix_complex_lem_9 hτ]
  congr 1
  rw [← exp_eq_of_complex_lem_9 _ (p ⬝ᵥ auxDef_13957 c.2)]
  congr 1
  rw [complex_eq_lem_33, complex_eq_lem_160]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, complex_eq_lem_276]
  field_simp
  ring

private lemma complex_deriv_eq_lem_45 {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have h_step_55675 : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [h_step_55675] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with h_step_47527
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [h_step_47527, dotProduct]
  have aux_sym_8385 : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have h_step_21865 : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [h_step_21865]
    exact (L.hasFDerivAt).const_add κ
  have hd := aux_sym_8385.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma complex_deriv_of_matrix_lem_11 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (c : aux_sym_10374 g M) : Differentiable ℂ fun w => aux_sym_3667 M τ w c :=
  differentiableOn_univ.mp (aux_lem_15788 g M τ hτ c).differentiableOn

private lemma complex_deriv_of_matrix_lem_20 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (k : Fin g) (c : aux_sym_10374 g M) :
    Differentiable ℂ (matrixComplexDerivDef_13 M τ k c) := by
  have h := differentiableOn_univ.mp ((aux_lem_15788 g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma eq_of_matrix_complex_lem_136 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : aux_sym_10374 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixComplexDef_114 M τ k b c (w + complexDef_594 ((M : ℤ) • q)) = matrixComplexDef_114 M τ k b c w := by
  have aux_sym_11019 : ∀ d : aux_sym_10374 g M,
      matrixComplexDerivDef_13 M τ k d (w + complexDef_594 ((M : ℤ) • q)) = matrixComplexDerivDef_13 M τ k d w := by
    intro d
    unfold matrixComplexDerivDef_13
    rw [← fderiv_comp_add_right]
    simp only [eq_of_matrix_complex_lem_57]
  unfold matrixComplexDef_114
  rw [aux_sym_11019, aux_sym_11019, eq_of_matrix_complex_lem_57, eq_of_matrix_complex_lem_57]

private lemma complex_exp_of_matrix_lem_18 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (k : Fin g) (b c : aux_sym_10374 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixComplexDef_114 M τ k b c (w + τ *ᵥ complexDef_594 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complexDef_594 p ⬝ᵥ τ *ᵥ complexDef_594 p)) +
        ((-(2 * Real.pi * I * M)) • complexDef_594 p) ⬝ᵥ w) ^ 2 * matrixComplexDef_114 M τ k b c w := by
  have aux_sym_11019 : ∀ d : aux_sym_10374 g M, matrixComplexDerivDef_13 M τ k d (w + τ *ᵥ complexDef_594 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (complexDef_594 p ⬝ᵥ τ *ᵥ complexDef_594 p)) +
        ((-(2 * Real.pi * I * M)) • complexDef_594 p) ⬝ᵥ w) * (matrixComplexDerivDef_13 M τ k d w +
          (((-(2 * Real.pi * I * M)) • complexDef_594 p) ⬝ᵥ Pi.single k 1) * aux_sym_3667 M τ w d) :=
    fun d => complex_deriv_eq_lem_45 (complex_deriv_of_matrix_lem_11 hτ d) _ _ _
      (fun x => complex_exp_of_matrix_lem_15 hτ.1 d p x) w _
  unfold matrixComplexDef_114
  rw [aux_sym_11019, aux_sym_11019, complex_exp_of_matrix_lem_15 hτ.1, complex_exp_of_matrix_lem_15 hτ.1]
  ring

private lemma complex_of_matrix_lem_35 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (k : Fin g) (b c : aux_sym_10374 g M) :
    matrixComplexDerivDef_6 (M ^ 2 + M ^ 2) τ fun z => matrixComplexDef_114 M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => matrixComplexDef_114 M τ k b c w := by
    simp only [matrixComplexDef_114]
    exact ((complex_deriv_of_matrix_lem_11 hτ b).mul (complex_deriv_of_matrix_lem_20 hτ k c)).sub
      ((complex_deriv_of_matrix_lem_11 hτ c).mul (complex_deriv_of_matrix_lem_20 hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • complexDef_594 m = complexDef_594 ((M : ℤ) • m) by
      rw [complex_eq_lem_160, Int.cast_natCast], eq_of_matrix_complex_lem_136]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ complexDef_594 m) = τ *ᵥ complexDef_594 ((M : ℤ) • m) by
      rw [complex_eq_lem_160, Int.cast_natCast, mulVec_smul], complex_exp_of_matrix_lem_18 hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma mvpoly_complex_ne_zero_of_matrix_lem {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (b : aux_sym_10374 g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ aux_decl_924 (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ, ∀ z, aux_sym_3667 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = aux_sym_3667 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        aux_sym_3667 M τ ((M : ℂ) • z) a / aux_sym_3667 M τ ((M : ℂ) • z) b) P := by
  have aux_sym_8385 : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : aux_sym_10374 g M => fun z => aux_sym_3667 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (aux_sym_10374 g M) ℂ, ∀ z, aux_sym_3667 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = aux_sym_3667 M τ ((M : ℂ) • z) b * eval (fun a =>
          aux_sym_3667 M τ ((M : ℂ) • z) a / aux_sym_3667 M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := aux_sym_8385 f (submodule_complex_mem_of_matrix_lem hτ hf)
    obtain ⟨Q, hQ⟩ := aux_sym_8385 h (submodule_complex_mem_of_matrix_lem hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma complex_deriv_lem_127 {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem aux_lem_8948 : mvpolyMatrixComplexDef_37 := by
  intro g
  obtain ⟨N₀, hN₀⟩ := aux_lem_9713 g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_step_22929 : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := mvpoly_complex_ne_zero_of_matrix_lem hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (complex_of_matrix_lem_35 hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ h_step_22929, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [complex_deriv_lem_127 ((complex_deriv_of_matrix_lem_11 hτ c) w)
    ((complex_deriv_of_matrix_lem_11 hτ b) w) hw]
  have hW : aux_sym_3667 M τ w b * fderiv ℂ (fun x => aux_sym_3667 M τ x c) w (Pi.single k 1) -
      aux_sym_3667 M τ w c * fderiv ℂ (fun x => aux_sym_3667 M τ x b) w (Pi.single k 1) =
        matrixComplexDef_114 M τ k b c w := rfl
  rw [hW, h]
  field_simp

end aux_sym_5167.aux_sym_6953
