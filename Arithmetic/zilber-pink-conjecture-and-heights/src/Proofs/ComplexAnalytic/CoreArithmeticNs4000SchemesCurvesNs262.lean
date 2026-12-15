import Proofs.ComplexAnalytic.CoreArithmeticNs4000ArtinGaloisEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure SchemesCurvesNs262 (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : PolynomialRingsNs232 Ω
  sq : J * J = -1
  sp : Jᵀ * artin_galois_iff_lem_86 Ω + artin_galois_iff_lem_86 Ω * J = 0
  TensorLiouvilleStruct26 : ∀ m, χ m * χ m = 1
  artin_galois_prop_lem_1672 : Θ ∈ submoduleMatrixDef Ω J
  law : ∀ m, L Ω (submoduleDef_248 m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ submoduleMatrixDef Ω J, (∀ m, L Ω (submoduleDef_248 m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem PolynomialRingsNs232.self (h : PolynomialRingsNs232 Ω) (x : ι → ℂ) : artinGaloisDef_26 Ω x x = 0 := by linear_combination (1 / 2) * h.matrix_linear_mem_lem_14 x x
theorem complex_analytic_iff_lem_46 {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (artinGaloisDef_26 Ω x y / 2) * f y := by
  have key : ∀ y, ex (artinGaloisDef_26 Ω x y / 2) * ex (-artinGaloisDef_26 Ω x y / 2) = 1 := fun y => by
    rw [← artin_galois_eq_lem_10166, ← torus_fourier_ne_zero_lem]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [complex_analytic_eq_of_matrix_lem, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (artinGaloisDef_26 Ω x y / 2) * this - f (y + x) * key y
  · simp only [complex_analytic_eq_of_matrix_lem, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem complex_analytic_eq_lem_636 (matrix_eq_zero_lem_168 : J * J = -1) (q : ι → ℂ) : matrixMatrixDef_14 J *ᵥ (matrixMatrixDef_14 J *ᵥ q + I • q) = I • (matrixMatrixDef_14 J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, matrix_eq_zero_lem_168, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace SchemesCurvesNs262
variable (D : SchemesCurvesNs262 Ω χ J Θ)
include D
theorem complex_analytic_eq_lem_464 (m m' : ι → ℤ) : χ m * χ m' = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) (submoduleDef_248 m') / 2) * χ (m + m') := by
  have := complex_analytic_eq_of_matrix_lem_22 D.form (submoduleDef_248 m) (submoduleDef_248 m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem complex_analytic_eq_lem_908 (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.complex_analytic_eq_lem_464 m m
  rw [D.TensorLiouvilleStruct26, D.form.self, zero_div, torus_fourier_ne_zero_lem, one_mul] at this; exact this.symm
theorem complex_analytic_eq_lem_942 : χ 0 = 1 := by simpa using D.complex_analytic_eq_lem_908 0
theorem complex_analytic_eq_lem_116 (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.complex_analytic_eq_lem_464 m (m' + m')
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 m) (matrix_mem_lem_242 m')
  rw [D.complex_analytic_eq_lem_908, map_add, complex_analytic_eq_lem_866, hn, add_self_div_two, artin_galois_ne_zero_lem_124] at this
  simpa using this.symm
theorem complex_analytic_mem_lem_106 (m : ι → ℤ) (y : ι → ℂ) : Θ (y + submoduleDef_248 m) = χ m * ex (artinGaloisDef_26 Ω (submoduleDef_248 m) y / 2) * Θ y := complex_analytic_iff_lem_46.1 (D.law m) y
theorem complex_analytic_eq_lem_698 {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ complexAnalyticDef_22 ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (artinGaloisDef_26 Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_15176
  rw [two_smul, ← map_add, D.complex_analytic_mem_lem_106, D.complex_analytic_eq_lem_908, map_add, complex_analytic_eq_lem_564, add_self_div_two, one_mul]
theorem convex_measure_exists_lem_240 {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ complexAnalyticDef_22 ι) (core_arithmetic_eq_lem_15176 : v ∈ complexAnalyticDef_22 ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω core_arithmetic_eq_lem_15176 hy
  rw [mul_smul, D.complex_analytic_eq_lem_698 (complex_analytic_mem_lem_140 N core_arithmetic_eq_lem_15176), complex_analytic_eq_lem_218, ← complex_analytic_eq_zero_lem_10, hn, artin_galois_ne_zero_lem_124, one_mul]
theorem norm_eq_lem_320 {y v : ι → ℂ} (hy : PolynomialRingsNs1248 y) (core_arithmetic_eq_lem_15176 : v ∈ complexAnalyticDef_22 ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := matrix_eq_zero_lem_110 Ω (complex_analytic_lt_lem_34 core_arithmetic_eq_lem_15176).core_arithmetic_le_lem_14 hy
  obtain ⟨m, rfl⟩ := core_arithmetic_eq_lem_15176
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.TensorLiouvilleStruct26 m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.complex_analytic_mem_lem_106, norm_mul, norm_mul, h2, exp_norm_eq_lem_4]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, PolynomialRingsNs1248 r ∧ matrixMatrixDef_14 J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨sumDef ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, complex_analytic_eq_lem_640 _, complex_analytic_eq_lem_636 D.sq (sumDef fun i => (y i).im), ?_⟩
  rw [complex_analytic_eq_of_matrix_lem_26]; ext i; apply Complex.ext <;> simp [sumDef]

theorem complex_analytic_eq_of_norm_lem {p : ι → ℂ} (hp : PolynomialRingsNs1248 p) (h : ∀ y, ComplexAnalyticNs62 y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.artin_galois_prop_lem_1672.1.1
  have hf := complex_analytic_mem_of_matrix_lem_6 D.form D.artin_galois_prop_lem_1672 p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, core_arithmetic_eq_lem_15176, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := complex_analytic_prop_of_closed_abs_lem (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v core_arithmetic_eq_lem_15176, D.artin_galois_prop_lem_1672.2 v core_arithmetic_eq_lem_15176, norm_mul, norm_mul, hfd, complex_analytic_eq_of_matrix_lem, norm_mul, this, exp_norm_eq_lem_4 (-artinGaloisDef_26 Ω p r / 2)]
    simp [matrix_eq_zero_lem_110 Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.artin_galois_prop_lem_1672.1.2 y q
    have coeff_ne_zero_of_val_lem : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (coeff_ne_zero_of_val_lem.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (coeff_ne_zero_of_val_lem.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, coeff_ne_zero_of_val_lem] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, complex_analytic_eq_of_matrix_lem, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (submoduleDef_248 m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.TensorLiouvilleStruct26 m)
  rw [hfd, complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, add_right_comm, D.complex_analytic_mem_lem_106, D.complex_analytic_mem_lem_106] at h5
  obtain ⟨n, hn⟩ := complex_analytic_eq_lem_660 (a := -artinGaloisDef_26 Ω p (y + submoduleDef_248 m) / 2 + artinGaloisDef_26 Ω (submoduleDef_248 m) (y + p) / 2)
    (b := -artinGaloisDef_26 Ω p y / 2 + artinGaloisDef_26 Ω (submoduleDef_248 m) y / 2) (by
      rw [artin_galois_eq_lem_10166, artin_galois_eq_lem_10166]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have core_arithmetic_eq_lem_23628 : artinGaloisDef_26 Ω p (submoduleDef_248 m) = p i := by
    rw [← matrix_eq_lem_1022, D.form.det_sum_exists_lem]; simp [dotProduct, complex_analytic_eq_lem_268, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [complex_analytic_eq_lem_866] at hn
  push_cast; linear_combination -hn - core_arithmetic_eq_lem_23628 + (1 / 2) * D.form.matrix_linear_mem_lem_14 p (submoduleDef_248 m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleMatrixDef Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (submoduleDef_248 (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, ComplexAnalyticNs62 x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (submoduleDef_248 m) with hM
  have h_le_hyp_6800 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 Ω (matrix_mem_lem_242 m) (matrix_mem_lem_242 m')
    simp only [hM, LinearMap.smul_apply, map_smul, complex_analytic_eq_of_matrix_lem_22 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← artin_galois_eq_lem_10166, add_halves, artin_galois_ne_zero_lem_124]
    have h2 := D.complex_analytic_eq_lem_464 m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let IsPolynomialRingsExistsPred102 : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + IsPolynomialRingsExistsPred102 m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + IsPolynomialRingsExistsPred102 m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, IsPolynomialRingsExistsPred102, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + IsPolynomialRingsExistsPred102 m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.complex_analytic_eq_lem_908, one_smul]
    rw [h_le_hyp_6800, h1, ← h_le_hyp_6800, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.complex_analytic_eq_lem_942, matrix_eq_lem_1284, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have h_step_hyp_13306 : ∀ m, ψ (k ⬝ᵥ IsPolynomialRingsExistsPred102 m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (IsPolynomialRingsExistsPred102 m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := polynomial_rings_eq_of_matrix_lem_166 (-Ω) *ᵥ ((e : ℂ)⁻¹ • submoduleDef_248 (lift k)) with hx
  have hxq : ComplexAnalyticNs62 x := ((complex_analytic_lt_lem_34 (matrix_mem_lem_242 _)).core_arithmetic_eq_lem_300 (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ IsPolynomialRingsExistsPred102 m) = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) := fun m => by
    have : k ⬝ᵥ IsPolynomialRingsExistsPred102 m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, IsPolynomialRingsExistsPred102]
    rw [this, hx, D.form.det_sum_exists_lem, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, complex_analytic_eq_lem_268, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ submoduleMatrixDef Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (complex_analytic_mem_of_matrix_lem_6 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (complex_analytic_mem_of_matrix_lem_6 D.form hGH x) fun m => by
    conv_rhs => rw [← h_step_hyp_13306 m]
    simp only [hM, LinearMap.smul_apply, map_smul, complex_analytic_eq_of_matrix_lem_22 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) * ex (artinGaloisDef_26 Ω x (submoduleDef_248 m) / 2) = ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x / 2) := by
      rw [← artin_galois_eq_lem_10166]; congr 1; linear_combination (1 / 2) * D.form.matrix_linear_mem_lem_14 x (submoduleDef_248 m)
    linear_combination -this - ex (artinGaloisDef_26 Ω (submoduleDef_248 m) x) * ex (artinGaloisDef_26 Ω x (submoduleDef_248 m) / 2) * D.TensorLiouvilleStruct26 m
  have hc0 : c ≠ 0 := fun h => complex_analytic_ne_zero_of_matrix_lem_2 x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, complex_analytic_eq_of_matrix_lem_22 D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (complex_analytic_lt_lem_34 (matrix_mem_lem_242 _)), rfl⟩)))
end SchemesCurvesNs262

theorem complex_analytic_eq_lem_364 (x y : ι ⊕ ι → ℂ) :
    artinGaloisDef_26 (fromBlocks Ω 0 0 Ω) x y = artinGaloisDef_26 Ω (x ∘ .inl) (y ∘ .inl) + artinGaloisDef_26 Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [artinGaloisDef_26, dotProduct, mulVec, matrix_eq_lem_2764]
theorem complex_analytic_iff_lem_28 (v : ι ⊕ ι → ℂ) : matrixMatrixDef_14 (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    matrixMatrixDef_14 J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ matrixMatrixDef_14 J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, matrix_eq_lem_1272]
theorem SchemesCurvesNs262.sum_prod_mem_of_mvpoly_poly_lem (D : SchemesCurvesNs262 Ω χ J Θ) : SchemesCurvesNs262 (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have h_le_hyp_10594 : artin_galois_iff_lem_86 (fromBlocks Ω 0 0 Ω) = fromBlocks (artin_galois_iff_lem_86 Ω) 0 0 (artin_galois_iff_lem_86 Ω) := by
    ext (i | i) (j | j) <;> simp [matrix_eq_lem_1920]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩, fun m => complex_analytic_iff_lem_46.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.mvpolyPolySumDef_28, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [h_le_hyp_10594, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.TensorLiouvilleStruct26 (m ∘ .inl) + D.TensorLiouvilleStruct26 (m ∘ .inr)
  · have := (D.artin_galois_prop_lem_1672.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.artin_galois_prop_lem_1672.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (complex_analytic_iff_lem_28 v).1 core_arithmetic_eq_lem_15176
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.artin_galois_prop_lem_1672.2 _ h1, D.artin_galois_prop_lem_1672.2 _ h2, complex_analytic_eq_lem_364, neg_add, add_div, artin_galois_eq_lem_10166]; ring
  · change Θ (y ∘ .inl + submoduleDef_248 (m ∘ .inl)) * Θ (y ∘ .inr + submoduleDef_248 (m ∘ .inr)) = _
    rw [D.complex_analytic_mem_lem_106, D.complex_analytic_mem_lem_106, complex_analytic_eq_lem_364, add_div, artin_galois_eq_lem_10166]
    change _ = _ * (ex (artinGaloisDef_26 Ω (submoduleDef_248 (m ∘ .inl)) _ / 2) * ex (artinGaloisDef_26 Ω (submoduleDef_248 (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩ fun m => complex_analytic_iff_lem_46.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((complex_analytic_iff_lem_28 _).2 ⟨core_arithmetic_eq_lem_15176, by simp⟩) (Sum.elim y z)
        rw [complex_analytic_eq_lem_364] at this
        simpa [complex_analytic_eq_zero_lem_70, ← Sum.elim_add_add] using this
      · have := complex_analytic_iff_lem_46.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : submoduleDef_248 (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (submoduleDef_248 m) 0 := by ext (i | i) <;> simp [complex_analytic_eq_lem_268]
        rw [h, complex_analytic_eq_lem_364] at this
        simpa [complex_analytic_eq_zero_lem_70, ← Sum.elim_add_add, D.complex_analytic_eq_lem_942] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩ fun m => complex_analytic_iff_lem_46.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((complex_analytic_iff_lem_28 _).2 ⟨by simp, core_arithmetic_eq_lem_15176⟩) (Sum.elim y₀ y)
        rw [complex_analytic_eq_lem_364] at this
        simpa [complex_analytic_eq_zero_lem_70, ← Sum.elim_add_add] using this
      · have := complex_analytic_iff_lem_46.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : submoduleDef_248 (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (submoduleDef_248 m) := by ext (i | i) <;> simp [complex_analytic_eq_lem_268]
        rw [h, complex_analytic_eq_lem_364] at this
        simpa [complex_analytic_eq_zero_lem_70, ← Sum.elim_add_add, D.complex_analytic_eq_lem_942] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end MatrixLinearNs2372.CoreArithmeticNs4000
