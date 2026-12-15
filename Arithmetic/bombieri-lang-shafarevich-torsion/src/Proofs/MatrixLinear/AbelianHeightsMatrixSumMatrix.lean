module
public import Proofs.PolynomialRings.AbelianHeightsMatrix878

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def matrixSumMatrixDef_34 (Δ : Matrix (Fin g) (Fin g) ℂ) : matrixDef_580 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then Δ p.1.1 p.1.1 / 2 else Δ p.1.1 p.1.2

private theorem matrix_linear_eq_lem_6528 (p : matrixDef_580 g) (i j : Fin g) :
    matrixDef_632 p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [matrixDef_632, Matrix.single_apply]

private theorem matrix_linear_eq_of_matrix_sum_lem_10 {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, matrixSumMatrixDef_34 Δ p • matrixDef_632 p = Δ := by
  ext i j
  rw [Matrix.sum_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [matrixSumMatrixDef_34, matrix_linear_eq_lem_6528, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ _ coeff_ne_zero_of_val_lem
      simp only [Matrix.smul_apply, matrix_linear_eq_lem_6528, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
      · rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrixSumMatrixDef_34, matrix_linear_eq_lem_6528]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ _ coeff_ne_zero_of_val_lem
      simp only [Matrix.smul_apply, matrix_linear_eq_lem_6528, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
      · rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [matrixSumMatrixDef_34, matrix_linear_eq_lem_6528, h.ne, h.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ coeff_ne_zero_of_val_lem
      simp only [Matrix.smul_apply, matrix_linear_eq_lem_6528, smul_eq_mul]
      rw [ite_eq_right, ite_eq_right, add_zero, mul_zero]
      · rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
      · rintro ⟨rfl, rfl⟩
        exact absurd hab (not_le.2 h)
    · simp

private theorem diff_eq_of_matrix_lem_14 (hs : IsMatrixNormExistsPred8) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (z₀ w : Fin g → ℂ) {μ₀ : ℂ}
    (h₀ : Siegel (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel (τ₀ + μ • Δ) ∧ ∀ c : CoreArithmeticNs3768 g M,
      DifferentiableAt ℂ (fun ν => matrixDef_362 M (τ₀ + ν • Δ) (z₀ + ν • w) c) μ := by
  obtain ⟨ε, hε0, hε, hθ⟩ := hs g M _ h₀
  let T : ℂ → (matrixDef_580 g → ℂ) × (Fin g → ℂ) := fun ν => ((ν - μ₀) • matrixSumMatrixDef_34 Δ, z₀ + ν • w)
  have h_step_hyp_260 : ∀ ν, matrixSumMatrixDef_22 (τ₀ + μ₀ • Δ) (T ν).1 = τ₀ + ν • Δ := by
    intro ν
    have e : ∑ p, ((ν - μ₀) • matrixSumMatrixDef_34 Δ) p • matrixDef_632 p = (ν - μ₀) • Δ := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, matrix_linear_eq_of_matrix_sum_lem_10 hΔ]
    change τ₀ + μ₀ • Δ + ∑ p, ((ν - μ₀) • matrixSumMatrixDef_34 Δ) p • matrixDef_632 p = _
    rw [e, sub_smul]
    abel
  have hT : Differentiable ℂ T := by
    intro ν
    exact (((differentiableAt_id).sub_const μ₀).smul_const _).prodMk
      ((differentiableAt_const _).add ((differentiableAt_id).smul_const _))
  have hO : IsOpen (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have val_fld_2864 : T μ₀ ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    simp [T, hε0]
  filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds val_fld_2864)] with ν hν
  refine ⟨?_, fun c => ?_⟩
  · rw [← h_step_hyp_260]
    exact hε _ (by simpa using (Set.mem_prod.1 hν).1)
  · have hd := ((hθ c).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hν)
    refine (hd.comp ν (hT ν)).congr_of_eventuallyEq (Eventually.of_forall fun ν' => ?_)
    change _ = matrixDef_362 M (matrixSumMatrixDef_22 (τ₀ + μ₀ • Δ) (T ν').1) (T ν').2 c
    rw [h_step_hyp_260]

private theorem diff_eq_of_mvpoly_poly_lem_16 {σ : Type} {x : ℂ → σ → ℂ} {μ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun ν => x ν i) μ) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℂ (fun ν => aeval (x ν) P) μ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx i)

private def matrixDef_696 (M : ℕ) (s r : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (s • matrixDef_484 M τ) (r • fun c => matrixDef_362 M τ z c)

private theorem diff_eventually_of_mvpoly_poly_lem_2 (hs : IsMatrixNormExistsPred8) (M : ℕ)
    {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) (s₀ s₁ r₀ r₁ : ℂ) (z₀ w : Fin g → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) {μ₀ : ℂ}
    (h₀ : Siegel (τ₀ + μ₀ • Δ)) :
    ∀ᶠ μ in 𝓝 μ₀, Siegel (τ₀ + μ • Δ) ∧ DifferentiableAt ℂ (fun ν => aeval
      (matrixDef_696 M (s₀ + ν * s₁) (r₀ + ν * r₁) (τ₀ + ν • Δ) (z₀ + ν • w)) P) μ := by
  filter_upwards [diff_eq_of_matrix_lem_14 hs M hΔ z₀ w h₀,
    diff_eq_of_matrix_lem_14 hs M hΔ 0 0 h₀] with μ hμ hμ'
  refine ⟨hμ.1, diff_eq_of_mvpoly_poly_lem_16 (fun i => ?_) P⟩
  rcases i with c | c
  · have := ((differentiableAt_const s₀).add ((differentiableAt_id).mul_const s₁)).mul (hμ'.2 c)
    simp only [smul_zero, add_zero] at this
    exact this
  · have := ((differentiableAt_const r₀).add ((differentiableAt_id).mul_const r₁)).mul (hμ.2 c)
    exact this

private theorem convex_abs_prop_of_matrix_lem {τ₀ Δ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : τ₀.IsSymm)
    (hΔ : Δ.IsSymm) : Convex ℝ {μ : ℂ | Siegel (τ₀ + μ • Δ)} := by
  intro a ha b hb u v hu core_arithmetic_eq_lem_15176 huv
  refine ⟨h_step_hyp_15398.add (hΔ.smul _), ?_⟩
  have e : (τ₀ + (u • a + v • b) • Δ).map Complex.im =
      u • (τ₀ + a • Δ).map Complex.im + v • (τ₀ + b • Δ).map Complex.im := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re]
    linear_combination (-(τ₀ i j).im) * huv
  rw [e]
  rcases hu.eq_or_lt with rfl | hu'
  · rw [zero_add] at huv
    subst huv
    simpa using hb.2
  · exact (ha.2.smul hu').add_posSemidef (hb.2.posSemidef.smul core_arithmetic_eq_lem_15176)

private theorem matrix_eq_lem_2674 : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem matrix_mem_lem_94 : IsPolynomialRingsEqPred102 := by
  intro hs g M
  have hmem : ∀ {s r : ℂ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ}, Siegel τ →
      matrixDef_696 M s r τ z ∈ IsMvpolyPolyIdealExistsPred84 g M := fun {s r τ z} hτ => ⟨τ, hτ, z, s, r, rfl⟩
  refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {P Q} hPQ => ?_⟩
  · have h1 : (1 : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) ∈
        mvpolyPolyIdealDef_52 g M := htop ▸ Submodule.mem_top
    simp only [mvpolyPolyIdealDef_52, mem_vanishingIdeal_iff] at h1
    simpa using h1 _ (hmem (s := 0) (r := 0) (z := 0) matrix_eq_lem_2674)
  · rw [or_iff_not_imp_left]
    intro hP
    simp only [mvpolyPolyIdealDef_52, mem_vanishingIdeal_iff, not_forall] at hP hPQ ⊢
    obtain ⟨x₁, ⟨τ₁, hτ₁, z₁, s₁, r₁, rfl⟩, hx₁⟩ := hP
    rintro x ⟨τ, hτ, z, s, r, rfl⟩
    have hΔ : (τ - τ₁).IsSymm := hτ.1.sub hτ₁.1
    let L : ℂ → CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ := fun ν =>
      matrixDef_696 M (s₁ + ν * (s - s₁)) (r₁ + ν * (r - r₁)) (τ₁ + ν • (τ - τ₁))
        (z₁ + ν • (z - z₁))
    let D : Set ℂ := {μ | Siegel (τ₁ + μ • (τ - τ₁))}
    have hL : ∀ (R : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) μ, μ ∈ D →
        ∀ᶠ ν in 𝓝 μ, ν ∈ D ∧ DifferentiableAt ℂ (fun ν => aeval (L ν) R) ν :=
      fun R μ h => diff_eventually_of_mvpoly_poly_lem_2 hs M hΔ s₁ (s - s₁) r₁ (r - r₁) z₁ (z - z₁) R h
    have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun μ h => (hL Q μ h).mono fun _ h => h.1
    have h_submodule_eq_hyp_14 : DifferentiableOn ℂ (fun ν => aeval (L ν) Q) D :=
      fun μ h => (hL Q μ h).self_of_nhds.2.differentiableWithinAt
    have h0 : (0 : ℂ) ∈ D := by simpa [D] using hτ₁
    have h1 : (1 : ℂ) ∈ D := by simpa [D] using hτ
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ν => aeval (L ν) Q) =ᶠ[𝓝 0] 0 := by
      have coeff_ne_zero_of_val_lem : ∀ᶠ ν in 𝓝 (0 : ℂ), aeval (L ν) P ≠ 0 :=
        (hL P 0 h0).self_of_nhds.2.continuousAt.eventually_ne (by simpa [L, matrixDef_696] using hx₁)
      filter_upwards [coeff_ne_zero_of_val_lem, hD.mem_nhds h0] with ν hν h_step_hyp_62
      have h := hPQ (L ν) (hmem h_step_hyp_62)
      rw [map_mul] at h
      exact (mul_eq_zero.1 h).resolve_left hν
    have h := (h_submodule_eq_hyp_14.analyticOnNhd hD).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_abs_prop_of_matrix_lem hτ₁.1 hΔ).isPreconnected h0 matrix_linear_eq_of_mvpoly_poly_lem_12 h1
    simpa [L, matrixDef_696] using h

end Arithmetic2.AbelianHeights
