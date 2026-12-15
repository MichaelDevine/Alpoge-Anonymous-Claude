module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial Filter Topology

private def matrixDef_268 {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * matrixDef_668 M τ c) (fun f => s ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f)

private lemma matrix_linear_eq_lem_11606 {g : ℕ} (p : matrixDef_580 g) (a b : Fin g) :
    matrixDef_632 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixDef_632, Matrix.single_apply]

private lemma sum_eq_of_matrix_lem_138 {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : matrixDef_580 g → ℂ, ∑ q, t q • matrixDef_632 q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, matrix_linear_eq_lem_11606]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : matrixDef_580 g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : matrixDef_580 g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma matrix_eq_lem_2674 (g : ℕ) : Siegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma matrix_linear_prop_of_matrix_lem_242 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : Siegel A)
    (hB : Siegel B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Siegel (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma diff_eq_of_matrix_lem_4 {g M : ℕ} (hθ : IsMatrixNormExistsPred6) (hW : IsMatrixNormExistsPred4)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : Siegel (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, Siegel (τ₀ + z • D)) ∧
    (∀ c : CoreArithmeticNs3768 g M,
      DifferentiableAt ℂ (fun z => matrixDef_668 M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => matrixDetMatrixDef_8 M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := sum_eq_of_matrix_lem_138 hD
  set σ := τ₀ + z₀ • D with hσ
  have h_step_hyp_45128 : ∀ z : ℂ, τ₀ + z • D = matrixSumMatrixDef_22 σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • matrixDef_632 p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [matrixSumMatrixDef_22, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [h_step_hyp_45128]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => matrixDef_668 M (matrixSumMatrixDef_22 σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => matrixDef_668 M (τ₀ + z • D) c) =
        (fun u => matrixDef_668 M (matrixSumMatrixDef_22 σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_step_hyp_45128 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => matrixDetMatrixDef_8 M (matrixSumMatrixDef_22 σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => matrixDetMatrixDef_8 M (τ₀ + z • D) f) =
        (fun u => matrixDetMatrixDef_8 M (matrixSumMatrixDef_22 σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_step_hyp_45128 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma diff_eq_of_mvpoly_poly_lem_16 {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_132 {g M : ℕ} (hθ : IsMatrixNormExistsPred6) (hW : IsMatrixNormExistsPred4)
    {P Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ IsMvpolyPolyIdealExistsPred112 g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (h_step_hyp_15398 : Siegel τ₀) (hτ₁ : Siegel τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (matrixDef_268 M s₀ τ₀) P ≠ 0) : aeval (matrixDef_268 M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with h_step_hyp_8568
  have hD : D.IsSymm := hτ₁.1.sub h_step_hyp_15398.1
  set Ω : Set ℂ := {z | Siegel (τ₀ + z • D)} with h_step_hyp_61992
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (diff_eq_of_matrix_lem_4 (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show Siegel _
    rw [e]
    exact matrix_linear_prop_of_matrix_lem_242 hz hw ha hb hab
  have h_eq_hyp_9734 : ∀ R : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (matrixDef_268 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := diff_eq_of_matrix_lem_4 (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (diff_eq_of_mvpoly_poly_lem_16 (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set IsCombinatoricsGraphLePred42 := fun z => aeval (matrixDef_268 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set mvpolyPolyProdDef_12 := fun z => aeval (matrixDef_268 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [h_step_hyp_61992] using h_step_hyp_15398
  have h1 : (1 : ℂ) ∈ Ω := by simpa [h_step_hyp_61992, h_step_hyp_8568] using hτ₁
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ z ∈ Ω, IsCombinatoricsGraphLePred42 z * mvpolyPolyProdDef_12 z = 0 := by
    intro z hz
    have := hPQ (matrixDef_268 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [IsCombinatoricsGraphLePred42, mvpolyPolyProdDef_12, matrixDef_268] using this
  have hP0 : IsCombinatoricsGraphLePred42 0 ≠ 0 := by simpa [IsCombinatoricsGraphLePred42] using hP
  have h_eventually_hyp_176 : ∀ᶠ z in 𝓝 (0 : ℂ), IsCombinatoricsGraphLePred42 z ≠ 0 :=
    ((h_eq_hyp_9734 P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have h_step_hyp_59024 : mvpolyPolyProdDef_12 =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [h_eventually_hyp_176, hopen.mem_nhds h0] with z hz h_mem_hyp_2812
    exact (mul_eq_zero.1 (mvpoly_poly_tot_deg_le_lem_206 z h_mem_hyp_2812)).resolve_left hz
  have witt_subspace_eq_zero_lem_174 := ((h_eq_hyp_9734 Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 h_step_hyp_59024 h1
  simpa [mvpolyPolyProdDef_12, h_step_hyp_8568] using witt_subspace_eq_zero_lem_174

public theorem mvpoly_poly_mem_lem_298 : IsPolynomialRingsEqPred226 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ) ∈ mvpolyPolyIdealDef_92 g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [mvpolyPolyIdealDef_92, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, matrix_eq_lem_2674 g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [mvpolyPolyIdealDef_92, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, h_step_hyp_15398, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact matrix_linear_eq_zero_of_mvpoly_poly_lem_132 hθ hW hPQ h_step_hyp_15398 hτ₁ s₁ hx₀

end Arithmetic2.AbelianHeights
