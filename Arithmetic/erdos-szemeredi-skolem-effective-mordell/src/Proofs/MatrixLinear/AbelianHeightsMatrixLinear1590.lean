module
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1590Part2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def matrixLinearDef_1590 {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma matrix_linear_eq_lem_2796 (m : ℤ) (u : Fin g → ℤ) :
    matrixDef_858 (m • u) = (m : ℂ) • matrixDef_858 u := by
  ext j; simp [matrixDef_858]

private lemma matrix_linear_eq_lem_4762 (u v : Fin g → ℤ) :
    matrixDef_858 u ⬝ᵥ matrixDef_858 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [matrixDef_858, dotProduct]

private lemma core_arithmetic_eq_lem_958 {M : ℕ} (a : Fin g → Fin M) :
    matrixDef_872 M a = (M : ℂ)⁻¹ • matrixDef_858 (matrixLinearDef_1590 a) := by
  ext j; simp [matrixDef_872, matrixDef_858, matrixLinearDef_1590, div_eq_inv_mul]

private lemma matrix_eq_lem_2032 (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def matrixDef_384 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : CoreArithmeticNs3768 g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => matrixDef_362 M τ x c) w (Pi.single k 1)

private def matrixDef_544 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : CoreArithmeticNs3768 g M) (w : Fin g → ℂ) : ℂ :=
  matrixDef_362 M τ w b * matrixDef_384 M τ k c w - matrixDef_362 M τ w c * matrixDef_384 M τ k b w

private lemma matrix_linear_eq_of_matrix_lem_310 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixDef_362 M τ (w + matrixDef_858 ((M : ℤ) • q)) c = matrixDef_362 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [matrix_linear_eq_of_matrix_lem_1186, matrix_linear_eq_of_matrix_lem_1186, matrix_linear_eq_of_matrix_lem_544]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (matrixLinearDef_1590 c.1 ⬝ᵥ q)]
  congr 1
  rw [core_arithmetic_eq_lem_958, matrix_linear_eq_lem_2796, smul_dotProduct, dotProduct_smul, matrix_linear_eq_lem_4762]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma matrix_linear_eq_of_matrix_lem_354 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : CoreArithmeticNs3768 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixDef_362 M τ (w + τ *ᵥ matrixDef_858 ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (matrixDef_858 p ⬝ᵥ τ *ᵥ matrixDef_858 p)) +
        ((-(2 * Real.pi * I * M)) • matrixDef_858 p) ⬝ᵥ w) * matrixDef_362 M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [matrix_linear_eq_of_matrix_lem_1186, matrix_linear_eq_of_matrix_lem_1186,
    matrix_linear_eq_of_matrix_lem_770 hτ]
  congr 1
  rw [← matrix_eq_lem_2032 _ (p ⬝ᵥ matrixLinearDef_1590 c.2)]
  congr 1
  rw [core_arithmetic_eq_lem_958, matrix_linear_eq_lem_2796]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, matrix_linear_eq_lem_4762]
  field_simp
  ring

private lemma deriv_eq_of_diff_lem_72 {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have h_eq_hyp_9734 : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [h_eq_hyp_9734] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with h_log_abs_hyp_20
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [h_log_abs_hyp_20, dotProduct]
  have matrixLinearDef_1242 : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have h_eq_hyp_3864 : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [h_eq_hyp_3864]
    exact (L.hasFDerivAt).const_add κ
  have hd := matrixLinearDef_1242.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma diff_eq_of_matrix_lem_10 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (c : CoreArithmeticNs3768 g M) : Differentiable ℂ fun w => matrixDef_362 M τ w c :=
  differentiableOn_univ.mp (matrix_linear_eq_lem_6734 g M τ hτ c).differentiableOn

private lemma diff_prop_of_matrix_lem_4 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (k : Fin g) (c : CoreArithmeticNs3768 g M) :
    Differentiable ℂ (matrixDef_384 M τ k c) := by
  have h := differentiableOn_univ.mp ((matrix_linear_eq_lem_6734 g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma matrix_linear_eq_of_matrix_lem_614 {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : CoreArithmeticNs3768 g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixDef_544 M τ k b c (w + matrixDef_858 ((M : ℤ) • q)) = matrixDef_544 M τ k b c w := by
  have core_arithmetic_le_lem_6836 : ∀ d : CoreArithmeticNs3768 g M,
      matrixDef_384 M τ k d (w + matrixDef_858 ((M : ℤ) • q)) = matrixDef_384 M τ k d w := by
    intro d
    unfold matrixDef_384
    rw [← fderiv_comp_add_right]
    simp only [matrix_linear_eq_of_matrix_lem_310]
  unfold matrixDef_544
  rw [core_arithmetic_le_lem_6836, core_arithmetic_le_lem_6836, matrix_linear_eq_of_matrix_lem_310, matrix_linear_eq_of_matrix_lem_310]

private lemma matrix_linear_eq_of_matrix_lem_534 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (k : Fin g) (b c : CoreArithmeticNs3768 g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    matrixDef_544 M τ k b c (w + τ *ᵥ matrixDef_858 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (matrixDef_858 p ⬝ᵥ τ *ᵥ matrixDef_858 p)) +
        ((-(2 * Real.pi * I * M)) • matrixDef_858 p) ⬝ᵥ w) ^ 2 * matrixDef_544 M τ k b c w := by
  have core_arithmetic_le_lem_6836 : ∀ d : CoreArithmeticNs3768 g M, matrixDef_384 M τ k d (w + τ *ᵥ matrixDef_858 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (matrixDef_858 p ⬝ᵥ τ *ᵥ matrixDef_858 p)) +
        ((-(2 * Real.pi * I * M)) • matrixDef_858 p) ⬝ᵥ w) * (matrixDef_384 M τ k d w +
          (((-(2 * Real.pi * I * M)) • matrixDef_858 p) ⬝ᵥ Pi.single k 1) * matrixDef_362 M τ w d) :=
    fun d => deriv_eq_of_diff_lem_72 (diff_eq_of_matrix_lem_10 hτ d) _ _ _
      (fun x => matrix_linear_eq_of_matrix_lem_354 hτ.1 d p x) w _
  unfold matrixDef_544
  rw [core_arithmetic_le_lem_6836, core_arithmetic_le_lem_6836, matrix_linear_eq_of_matrix_lem_354 hτ.1, matrix_linear_eq_of_matrix_lem_354 hτ.1]
  ring

private lemma matrix_linear_eq_of_matrix_lem_636 {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (k : Fin g) (b c : CoreArithmeticNs3768 g M) :
    IsDiffSubmoduleMatrixEqPred (M ^ 2 + M ^ 2) τ fun z => matrixDef_544 M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => matrixDef_544 M τ k b c w := by
    simp only [matrixDef_544]
    exact ((diff_eq_of_matrix_lem_10 hτ b).mul (diff_prop_of_matrix_lem_4 hτ k c)).sub
      ((diff_eq_of_matrix_lem_10 hτ c).mul (diff_prop_of_matrix_lem_4 hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • matrixDef_858 m = matrixDef_858 ((M : ℤ) • m) by
      rw [matrix_linear_eq_lem_2796, Int.cast_natCast], matrix_linear_eq_of_matrix_lem_614]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ matrixDef_858 m) = τ *ᵥ matrixDef_858 ((M : ℤ) • m) by
      rw [matrix_linear_eq_lem_2796, Int.cast_natCast, mulVec_smul], matrix_linear_eq_of_matrix_lem_534 hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma mvpoly_poly_ne_zero_of_matrix_lem {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (b : CoreArithmeticNs3768 g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ IsSubmoduleMatrixAbsExistsPred6 (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ, ∀ z, matrixDef_362 M τ ((M : ℂ) • z) b ≠ 0 →
      F z = matrixDef_362 M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        matrixDef_362 M τ ((M : ℂ) • z) a / matrixDef_362 M τ ((M : ℂ) • z) b) P := by
  have matrixLinearDef_1242 : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : CoreArithmeticNs3768 g M => fun z => matrixDef_362 M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ, ∀ z, matrixDef_362 M τ ((M : ℂ) • z) b ≠ 0 →
        f z = matrixDef_362 M τ ((M : ℂ) • z) b * eval (fun a =>
          matrixDef_362 M τ ((M : ℂ) • z) a / matrixDef_362 M τ ((M : ℂ) • z) b) P := by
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
    obtain ⟨P, hP⟩ := matrixLinearDef_1242 f (submodule_mem_of_matrix_lem_8 hτ hf)
    obtain ⟨Q, hQ⟩ := matrixLinearDef_1242 h (submodule_mem_of_matrix_lem_8 hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma deriv_eq_of_diff_lem_48 {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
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

theorem matrix_linear_eq_lem_3774 : IsMvpolyPolyMatrixExistsPred96 := by
  intro g
  obtain ⟨N₀, hN₀⟩ := core_arithmetic_eq_lem_7564 g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := mvpoly_poly_ne_zero_of_matrix_lem hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (matrix_linear_eq_of_matrix_lem_636 hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_806, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [deriv_eq_of_diff_lem_48 ((diff_eq_of_matrix_lem_10 hτ c) w)
    ((diff_eq_of_matrix_lem_10 hτ b) w) hw]
  have hW : matrixDef_362 M τ w b * fderiv ℂ (fun x => matrixDef_362 M τ x c) w (Pi.single k 1) -
      matrixDef_362 M τ w c * fderiv ℂ (fun x => matrixDef_362 M τ x b) w (Pi.single k 1) =
        matrixDef_544 M τ k b c w := rfl
  rw [hW, h]
  field_simp

end Arithmetic2.AbelianHeights
