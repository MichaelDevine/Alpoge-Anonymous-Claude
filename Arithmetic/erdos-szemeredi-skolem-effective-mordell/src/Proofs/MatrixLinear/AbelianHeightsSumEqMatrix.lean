module
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem sum_eq_of_matrix_lem_272 (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : matrixDef_580 g → ℂ, ∑ p, v p • matrixDef_632 p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : matrixDef_580 g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [matrixDef_632, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [matrixDef_632, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [matrixDef_632, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [matrixDef_632, h1, h2]
  · simp

private theorem matrix_linear_prop_of_matrix_lem_42 {A B : Matrix (Fin g) (Fin g) ℂ} (hA : Siegel A)
    (hB : Siegel B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Siegel ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold Siegel at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, val_fld_2436⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [mvpoly_poly_coeff_eq_lem_106]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (val_fld_2436.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using val_fld_2436

private theorem convex_abs_prop_of_matrix_lem_2 (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | Siegel (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact matrix_linear_prop_of_matrix_lem_42 hx hy ha hb hab

private theorem matrix_eq_lem_2674 : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem diff_eq_of_matrix_lem_22 (hS : IsMatrixNormExistsPred6) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : Siegel (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, Siegel (τ₀ + z • D)) ∧
      ∀ c : CoreArithmeticNs3768 g M,
        DifferentiableAt ℂ (fun z => matrixDef_668 M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := sum_eq_of_matrix_lem_272 D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have h_step_hyp_45128 : ∀ z : ℂ, τ₀ + z • D = matrixSumMatrixDef_22 (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • matrixDef_632 p = (z - z₀) • D := by
      rw [← core_arithmetic_eq_lem_15176, Finset.smul_sum]
      simp [smul_smul]
    unfold matrixSumMatrixDef_22
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : matrixDef_580 g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [h_step_hyp_45128 z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => matrixDef_668 M (τ₀ + z • D) c) =
        (fun t => matrixDef_668 M (matrixSumMatrixDef_22 (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← h_step_hyp_45128 z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem diff_eq_of_mvpoly_poly_lem_14 {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
    (hF : ∀ i, DifferentiableAt ℂ (fun z => F z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (F z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    fun_prop

theorem mvpoly_poly_mem_lem_70 : IsPolynomialRingsEqPred822 := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) ∈ mvpolyPolyIdealDef_102 g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : matrixDef_484 M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ IsMvpolyPolyIdealExistsPred106 g M :=
      ⟨_, matrix_eq_lem_2674, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold mvpolyPolyIdealDef_102 at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, h_step_hyp_15398, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with h_step_hyp_8568
    have hD : D.IsSymm := hτ₁.1.sub h_step_hyp_15398.1
    set Ω : Set ℂ := {z : ℂ | Siegel (τ₀ + z • D)} with h_step_hyp_61992
    let F : ℂ → CoreArithmeticNs3768 g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * matrixDef_668 M (τ₀ + z • D) c
    have h_mem_hyp_108 : ∀ z ∈ Ω, F z ∈ IsMvpolyPolyIdealExistsPred106 g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, matrixDef_484]⟩
    have h_diff_hyp_104 : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((diff_eq_of_matrix_lem_22 hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (diff_eq_of_matrix_lem_22 hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [h_step_hyp_61992] using h_step_hyp_15398
    have h1 : (1 : ℂ) ∈ Ω := by simpa [h_step_hyp_61992, h_step_hyp_8568] using hτ₁
    have hF0 : F 0 = s₀ • matrixDef_484 M τ₀ := by funext c; simp [F, matrixDef_484]
    have val_fld_1424 : F 1 = s₁ • matrixDef_484 M τ₁ := by funext c; simp [F, matrixDef_484, h_step_hyp_8568]
    have witt_subspace_eq_zero_lem_174 : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (h_mem_hyp_108 z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (diff_eq_of_mvpoly_poly_lem_14 F (h_diff_hyp_104 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (witt_subspace_eq_zero_lem_174 z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (diff_eq_of_mvpoly_poly_lem_14 F (h_diff_hyp_104 z hz) Q).differentiableWithinAt
    have core_arithmetic_eq_lem_7230 := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_abs_prop_of_matrix_lem_2 τ₀ D).isPreconnected h0 matrix_linear_eq_of_mvpoly_poly_lem_12
    simpa [val_fld_1424] using core_arithmetic_eq_lem_7230 h1

end Arithmetic2.AbelianHeights
