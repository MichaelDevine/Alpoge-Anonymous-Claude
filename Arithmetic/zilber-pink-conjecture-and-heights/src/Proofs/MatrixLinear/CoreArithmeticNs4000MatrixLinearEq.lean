import Proofs.LinearRecurrence.CoreArithmeticNs4000LinearRecurrenceEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem SchemesCurvesNs262.matrix_linear_eq_lem_11070 (D : SchemesCurvesNs262 Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + submoduleDef_248 m) Θ = (ex (-artinGaloisDef_26 Ω x (submoduleDef_248 m) / 2) * χ m) • L Ω x Θ := by
  have := complex_analytic_eq_of_matrix_lem_22 D.form x (submoduleDef_248 m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← artin_galois_eq_lem_10166, neg_div, neg_add_cancel, torus_fourier_ne_zero_lem, one_smul]
theorem SchemesCurvesNs262.matrix_linear_eq_lem_4622 (D : SchemesCurvesNs262 Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ complexAnalyticDef_22 ι) (core_arithmetic_eq_lem_15176 : v ∈ complexAnalyticDef_22 ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω hx core_arithmetic_eq_lem_15176
  obtain ⟨m, hm⟩ := complex_analytic_mem_lem_140 N core_arithmetic_eq_lem_15176
  rw [mul_smul, two_smul, ← hm, ← map_add, D.matrix_linear_eq_lem_11070, D.complex_analytic_eq_lem_908, map_add, complex_analytic_eq_lem_866, hm, complex_analytic_eq_zero_lem_10, ← complex_analytic_eq_lem_218, hn,
    complex_analytic_exists_lem_2 (b := 0) (-n) (by push_cast; ring), torus_fourier_ne_zero_lem, one_mul, one_smul]
theorem SchemesCurvesNs262.matrix_linear_eq_of_matrix_lem_408 (D : SchemesCurvesNs262 Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : MatrixLinearNs774 N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ complexAnalyticDef_22 ι) : L Ω (polynomial_rings_eq_of_matrix_lem_166 X *ᵥ x) Θ = L Ω (polynomial_rings_eq_of_matrix_lem_166 Y *ᵥ x) Θ := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := h.matrix_linear_exists_of_matrix_lem_40 hd hx
  rw [e, D.matrix_linear_eq_lem_4622 (complex_analytic_mem_of_matrix_lem_2 Y hx) core_arithmetic_eq_lem_15176]
theorem polynomial_rings_dvd_of_prime_lem_6 {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem matrix_mem_lem_188 {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ complexAnalyticDef_22 ι) (hy : c • y ∈ complexAnalyticDef_22 ι) : c • (x + y) ∈ complexAnalyticDef_22 ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ complexAnalyticDef_22 ι → σ (Θ y) = κ * witt_fld (polynomial_rings_eq_of_matrix_lem_166 (u N') *ᵥ y)
def PolynomialRingsRingNs (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι → σ (L Ω x Θ y) = c * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ x) witt_fld y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ witt_fld u κ) (hN : 0 < N) : PolynomialRingsRingNs Ω σ Θ witt_fld u N 0 0 κ := fun x hx => by
  simpa [complex_analytic_eq_of_matrix_lem, matrix_eq_zero_lem_200, torus_fourier_ne_zero_lem] using h.2 N _ (by positivity) dvd_rfl x hx
theorem PolynomialRingsRingNs.at (p : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ complexAnalyticDef_22 ι) :
    σ (L Ω x Θ y) = c * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u M') *ᵥ x) witt_fld y' := by
  rw [p x (complex_analytic_mem_lem_70 hd hx), ← D'.matrix_linear_eq_of_matrix_lem_408 (h.core_arithmetic_ne_zero_lem_468 _ _ (by positivity) (polynomial_rings_dvd_of_prime_lem_6 hd)) dvd_rfl hx,
    D'.matrix_linear_eq_of_matrix_lem_408 (h.core_arithmetic_ne_zero_lem_468 _ _ h0 hd') dvd_rfl hx]
theorem PolynomialRingsRingNs.discr_finrank_dvd_lem (p : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : PolynomialRingsRingNs Ω σ Θ witt_fld u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem PolynomialRingsRingNs.matrixDef_200 (p : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (F : PolynomialRingsNs232 Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ complexAnalyticDef_22 ι) (hx : (N : ℂ) • x ∈ complexAnalyticDef_22 ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ t) (L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ x) witt_fld) y' := by
  have e : ∀ a b, artinGaloisDef_26 Ω a b = -artinGaloisDef_26 Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.matrix_linear_mem_lem_14 a b)
  rw [complex_analytic_eq_of_matrix_lem_22 F, complex_analytic_eq_of_matrix_lem_22 F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (matrix_mem_lem_188 ht hx), e t, e (_ *ᵥ t),
    h.matrix_linear_eq_lem_9504 (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem PolynomialRingsRingNs.mvpoly_poly_eq_lem_4 (p : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (F : PolynomialRingsNs232 Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ complexAnalyticDef_22 ι) : PolynomialRingsRingNs Ω σ Θ witt_fld u N (y + t) (y' + polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-artinGaloisDef_26 Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-artinGaloisDef_26 Ω t y / 2))) := fun x hx => by
  have := p.matrixDef_200 h F hN ht hx
  rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (torus_fourier_ne_zero_lem_4 _)), mul_comm, this, mul_assoc]
theorem PolynomialRingsRingNs.shift (p : PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y y' c) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ complexAnalyticDef_22 ι) :
    PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * artinGaloisDef_26 Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω core_arithmetic_eq_lem_15176 (complex_analytic_mem_of_matrix_lem_2 (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize polynomial_rings_eq_of_matrix_lem_166 _ *ᵥ x = z at hn
  rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, add_right_comm, mul_smul, D'.complex_analytic_eq_lem_698 (complex_analytic_mem_lem_140 N core_arithmetic_eq_lem_15176), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  congr 2
  refine complex_analytic_exists_lem_2 (-n) ?_
  simp only [complex_analytic_eq_lem_866, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.matrix_linear_mem_lem_14 z v

def IsSubmoduleAbsMatrixExistsPred2 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', ComplexAnalyticNs196 f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c → PolynomialRingsRingNs Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ complexAnalyticDef_22 ι → ∀ v ∈ complexAnalyticDef_22 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem MatrixLinearNs1674.mvpoly_poly_exists_of_finrank_lem_4 (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (D : SchemesCurvesNs262 Ω χ' J' witt_fld) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, ComplexAnalyticNs62 x ∧ f = L Ω x Θ}) : IsSubmoduleAbsMatrixExistsPred2 Ω σ Θ witt_fld u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := complex_analytic_mem_of_matrix_lem_2 (u (2 * d ^ 2)) hx
    refine ⟨_, (complex_analytic_mem_of_matrix_lem_6 D.form D.artin_galois_prop_lem_1672 (polynomial_rings_eq_of_matrix_lem_166 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v core_arithmetic_eq_lem_15176 => ?_⟩⟩
    · rw [p.matrixDef_200 h D.form hN ht (complex_analytic_mem_lem_70 h1 hx), D.matrix_linear_eq_of_matrix_lem_408 (h.core_arithmetic_ne_zero_lem_468 _ _ (by positivity) (polynomial_rings_dvd_of_prime_lem_6 h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (complex_analytic_mem_lem_70 h1 hx') core_arithmetic_eq_lem_15176
      rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, add_right_comm, D.convex_measure_exists_lem_240 (matrix_mem_lem_188 hy (complex_analytic_mem_lem_70 h1 hx')) core_arithmetic_eq_lem_15176]
      congr 1
      refine (complex_analytic_exists_lem_2 n ?_).symm
      simp only [complex_analytic_eq_lem_866, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, complex_analytic_eq_lem_110 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v core_arithmetic_eq_lem_15176 => by simp only [Pi.add_apply, q y hy v core_arithmetic_eq_lem_15176, q' y hy v core_arithmetic_eq_lem_15176]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (complex_analytic_eq_lem_110 _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v core_arithmetic_eq_lem_15176 => by simp only [Pi.smul_apply, q y hy v core_arithmetic_eq_lem_15176]⟩

theorem matrix_linear_prop_of_prime_lem_12 {χ₁ χ₂ h_step_hyp_27192 h_step_hyp_37410 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_matrix_hyp_26 : Matrix ι ι ℝ} {h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_2392 h_step_hyp_3756 : (ι → ℂ) → ℂ}
    {u₁ tensorLiouvilleDef_56 : ℕ → Matrix ι ι ℤ} (D₁ : SchemesCurvesNs262 Ω χ₁ J₁ h_step_hyp_44734) (D₂ : SchemesCurvesNs262 Ω χ₂ J₂ h_step_hyp_59700) (D₁' : SchemesCurvesNs262 Ω h_step_hyp_27192 J₁' h_step_hyp_2392)
    (D₂' : SchemesCurvesNs262 Ω h_step_hyp_37410 h_matrix_hyp_26 h_step_hyp_3756) (h₁ : MatrixLinearNs1674 Ω σ h_step_hyp_44734 h_step_hyp_2392 u₁) (h₂ : MatrixLinearNs1674 Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ h_step_hyp_44734 h_step_hyp_2392 u₁ κ₁) (v₂ : Val σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56 κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 A * J₁ = J₂ * artin_galois_iff_lem_86 A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → MatrixLinearNs774 N (tensorLiouvilleDef_56 N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      PolynomialRingsRingNs Ω σ h_step_hyp_44734 h_step_hyp_2392 u₁ (N * N₀) y y' c →
      PolynomialRingsRingNs Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56 N ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A *ᵥ y) ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := linear_recurrence_eq_of_matrix_lem_2 hD hA
  have hβ := linear_recurrence_eq_of_matrix_lem_2 hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A with matrix_det_le_of_cont_lem
  set β := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 B with h_eq_hyp_6626
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_norm_le_lem hF ha
  have h_step_hyp_62102 : -(polynomial_rings_eq_of_matrix_lem_166 Ω * aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 (-(Ω * Aᵀ * Ω)) := by simp [matrix_det_le_of_cont_lem, matrix_eq_lem_1354]
  rw [h_step_hyp_62102] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  generalize -(Ω * Aᵀ * Ω) = A' at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  set a' := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' with h_step_hyp_53620
  have ha' : a'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a' = polynomial_rings_eq_of_matrix_lem_166 Ω := by
    calc a'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a' = (a * a')ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [core_arithmetic_le_lem_2850]; simp
  have h_eq_hyp_1068 : a * matrixMatrixDef_14 J₁ = matrixMatrixDef_14 J₂ * a := by
    rw [matrix_det_le_of_cont_lem, smul_mul_assoc, mul_smul_comm, ← matrix_eq_lem_2388, ← map_mul, ← map_mul, matrix_eq_zero_lem_168]
  have h_step_hyp_29296 : a' * matrixMatrixDef_14 J₂ = matrixMatrixDef_14 J₁ * a' := by
    rw [← mul_one (a' * _), ← core_arithmetic_le_lem_2850, ← mul_assoc, mul_assoc a', ← h_eq_hyp_1068, ← mul_assoc, core_arithmetic_le_lem_4728, one_mul]
  have hp := D₂.proj (complex_analytic_mem_of_matrix_lem_4 ha' h_step_hyp_29296 D₁.artin_galois_prop_lem_1672) (fun h => D₁.ne (funext fun y => by
      simpa [core_arithmetic_le_lem_4728] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ submoduleDef_248 (((2 * D : ℕ) : ℤ) • m) = submoduleDef_248 (A' *ᵥ m + A' *ᵥ m) := by
      rw [matrix_eq_lem_2930, h_step_hyp_53620, mulVec_smul, smul_mulVec, smul_smul, matrix_eq_lem_1022, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [complex_analytic_eq_of_matrix_lem_14 ha', this, D₁.law, D₁.complex_analytic_eq_lem_908, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.mvpoly_poly_exists_of_finrank_lem_4 D₁' (f := fun y => h_step_hyp_59700 (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [h_step_hyp_53620, smul_mulVec]; exact (hx.mul _).core_arithmetic_eq_lem_300 hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, complex_analytic_eq_of_matrix_lem_14 ha', mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.core_arithmetic_eq_lem_90 D₁'
  have core_arithmetic_eq_lem_7230 : G = (κ₂ / κ₁) • fun y => h_step_hyp_3756 (β *ᵥ y) := by
    refine funext (ComplexAnalyticNs196.sum_eq_of_matrix_lem_2 hG ((complex_analytic_eq_lem_110 _).mul (by simpa using D₂'.artin_galois_prop_lem_1672.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.core_arithmetic_eq_lem_300 hD
    replace ht := complex_analytic_mem_lem_70 (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ complexAnalyticDef_22 ι := by
      have := complex_analytic_mem_lem_140 D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (complex_analytic_mem_of_matrix_lem_2 (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := (matrix_zmod_iff_lem_18.2 (by simpa using (hw _ c).2) : MatrixLinearNs774 _ (u₁ _ * w _) 1).matrix_linear_exists_of_matrix_lem_40 dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (matrix_zmod_iff_lem_18.2 (by
      rw [map_mul, matrix_zmod_iff_lem_18.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        MatrixLinearNs774 (2 * (N * N₀) ^ 2) (tensorLiouvilleDef_56 (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).matrix_linear_exists_of_matrix_lem_40 dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (complex_analytic_mem_of_matrix_lem_2 A (complex_analytic_mem_of_matrix_lem_2 (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (polynomial_rings_eq_of_matrix_lem_166 (tensorLiouvilleDef_56 _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.convex_measure_exists_lem_240 (complex_analytic_mem_of_matrix_lem_2 _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [complex_analytic_eq_of_matrix_lem, matrix_eq_zero_lem_200, neg_zero, zero_div, torus_fourier_ne_zero_lem, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (polynomial_rings_eq_of_matrix_lem_166 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v core_arithmetic_eq_lem_15176, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ complexAnalyticDef_22 ι := by
    have := complex_analytic_mem_lem_140 N₀ (complex_analytic_mem_of_matrix_lem_2 A' hx)
    rw [h_step_hyp_53620, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ complexAnalyticDef_22 ι := by
    have := complex_analytic_mem_lem_140 D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.matrix_linear_eq_of_matrix_lem_408 (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (polynomial_rings_eq_of_matrix_lem_166 A), mulVec_smul (polynomial_rings_eq_of_matrix_lem_166 (u₁ _)),
    mulVec_smul (polynomial_rings_eq_of_matrix_lem_166 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, core_arithmetic_le_lem_2850, one_mulVec] at e2
  rw [complex_analytic_eq_of_matrix_lem_14 ha, mulVec_mulVec, core_arithmetic_le_lem_2850, one_mulVec, core_arithmetic_eq_lem_7230, map_smul, Pi.smul_apply, complex_analytic_eq_of_matrix_lem_14 hβ, ← e2,
    ← D₂'.matrix_linear_eq_of_matrix_lem_408 (h₂.core_arithmetic_ne_zero_lem_468 _ _ (by positivity) (polynomial_rings_dvd_of_prime_lem_6 (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem matrix_linear_eq_lem_9006 (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, complex_analytic_eq_lem_364, neg_add, add_div, artin_galois_eq_lem_10166, mul_mul_mul_comm]; rfl
theorem abs_iff_of_matrix_lem (a b c d : Matrix ι ι ℤ) : polynomial_rings_eq_of_matrix_lem_166 (fromBlocks a b c d) = fromBlocks (polynomial_rings_eq_of_matrix_lem_166 a) (polynomial_rings_eq_of_matrix_lem_166 b) (polynomial_rings_eq_of_matrix_lem_166 c) (polynomial_rings_eq_of_matrix_lem_166 d) := by
  ext (i | i) (j | j) <;> rfl
theorem matrix_linear_iff_lem_992 {p p' q q' : ι → ℂ} : PolynomialRingsRingNs (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => witt_fld (y ∘ .inl) * witt_fld (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ complexAnalyticDef_22 ι → (N : ℂ) • z ∈ complexAnalyticDef_22 ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ x) witt_fld p' * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ z) witt_fld q') := by
  simp only [PolynomialRingsRingNs, matrix_linear_eq_lem_9006, abs_iff_of_matrix_lem, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem PolynomialRingsRingNs.sum_prod_mem_of_mvpoly_poly_lem {q q' : ι → ℂ} {d : ℂ} (h : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h' : PolynomialRingsRingNs Ω σ Θ witt_fld u N q q' d) :
    PolynomialRingsRingNs (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => witt_fld (y ∘ .inl) * witt_fld (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  matrix_linear_iff_lem_992.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem matrix_linear_exists_lem_864 {p p' q q' : ι → ℂ} (h : PolynomialRingsRingNs (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => witt_fld (y ∘ .inl) * witt_fld (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, PolynomialRingsRingNs Ω σ Θ witt_fld u N p p' a ∧ PolynomialRingsRingNs Ω σ Θ witt_fld u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := matrix_linear_iff_lem_992.1 h
  refine ⟨c * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ z₀) witt_fld q' / σ (L Ω z₀ Θ q), c * L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * N ^ 2)) *ᵥ x₀) witt_fld p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem PolynomialRingsRingNs.const {c' : ℂ} (h : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h' : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end MatrixLinearNs2372.CoreArithmeticNs4000
