module

public import Proofs.MvPolynomial.MvpolyMatrixIdeal18

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial Filter Topology

private def matrixComplexDef_52 {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aux_sym_10374 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * matrixComplexDef_138 M τ c) (fun f => s ^ auxDef_4242 g * auxDef_8630 M τ f)

private lemma aux_eq_lem_13709 {g : ℕ} (p : auxDef_8359 g) (a b : Fin g) :
    matrixComplexDef_129 p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [matrixComplexDef_129, Matrix.single_apply]

private lemma complex_sum_eq_of_matrix_lem_3 {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : auxDef_8359 g → ℂ, ∑ q, t q • matrixComplexDef_129 q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, aux_eq_lem_13709]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : auxDef_8359 g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : auxDef_8359 g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma matrix_complex_lem_41 (g : ℕ) : AuxNs1421 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma of_matrix_complex_lem_108 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : AuxNs1421 A)
    (hB : AuxNs1421 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AuxNs1421 (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma complex_lem_67 {g M : ℕ} (hθ : matrixComplexDistDef_4) (hW : matrixComplexDistDef_3)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : AuxNs1421 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, AuxNs1421 (τ₀ + z • D)) ∧
    (∀ c : aux_sym_10374 g M,
      DifferentiableAt ℂ (fun z => matrixComplexDef_138 M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => auxDef_8630 M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := complex_sum_eq_of_matrix_lem_3 hD
  set σ := τ₀ + z₀ • D with hσ
  have h_step_39849 : ∀ z : ℂ, τ₀ + z • D = matrixComplexSumDef_16 σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • matrixComplexDef_129 p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [matrixComplexSumDef_16, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [h_step_39849]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => matrixComplexDef_138 M (matrixComplexSumDef_16 σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => matrixComplexDef_138 M (τ₀ + z • D) c) =
        (fun u => matrixComplexDef_138 M (matrixComplexSumDef_16 σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_step_39849 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => auxDef_8630 M (matrixComplexSumDef_16 σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => auxDef_8630 M (τ₀ + z • D) f) =
        (fun u => auxDef_8630 M (matrixComplexSumDef_16 σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, h_step_39849 z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma complex_deriv_of_mvpoly_lem_12 {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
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

private lemma aeval_eq_zero_of_mvpoly_matrix_lem_2 {g M : ℕ} (hθ : matrixComplexDistDef_4) (hW : matrixComplexDistDef_3)
    {P Q : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ matrixComplexDef_120 g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (h_step_13602 : AuxNs1421 τ₀) (hτ₁ : AuxNs1421 τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (matrixComplexDef_52 M s₀ τ₀) P ≠ 0) : aeval (matrixComplexDef_52 M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with h_step_7547
  have hD : D.IsSymm := hτ₁.1.sub h_step_13602.1
  set Ω : Set ℂ := {z | AuxNs1421 (τ₀ + z • D)} with h_step_54887
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (complex_lem_67 (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show AuxNs1421 _
    rw [e]
    exact of_matrix_complex_lem_108 hz hw ha hb hab
  have h_step_55675 : ∀ R : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (matrixComplexDef_52 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := complex_lem_67 (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (complex_deriv_of_mvpoly_lem_12 (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set aux_sym_6520 := fun z => aeval (matrixComplexDef_52 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set aux_sym_3294 := fun z => aeval (matrixComplexDef_52 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [h_step_54887] using h_step_13602
  have h1 : (1 : ℂ) ∈ Ω := by simpa [h_step_54887, h_step_7547] using hτ₁
  have aux_sym_8200 : ∀ z ∈ Ω, aux_sym_6520 z * aux_sym_3294 z = 0 := by
    intro z hz
    have := hPQ (matrixComplexDef_52 M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [aux_sym_6520, aux_sym_3294, matrixComplexDef_52] using this
  have hP0 : aux_sym_6520 0 ≠ 0 := by simpa [aux_sym_6520] using hP
  have h_step_43688 : ∀ᶠ z in 𝓝 (0 : ℂ), aux_sym_6520 z ≠ 0 :=
    ((h_step_55675 P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have h_step_52241 : aux_sym_3294 =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [h_step_43688, hopen.mem_nhds h0] with z hz h_step_36422
    exact (mul_eq_zero.1 (aux_sym_8200 z h_step_36422)).resolve_left hz
  have aux_sym_6647 := ((h_step_55675 Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 h_step_52241 h1
  simpa [aux_sym_3294, h_step_7547] using aux_sym_6647

public theorem aux_lem_30615 : auxDef_2423 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ) ∈ mvpolyIdealComplexDef_25 g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [mvpolyIdealComplexDef_25, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, matrix_complex_lem_41 g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [mvpolyIdealComplexDef_25, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, h_step_13602, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact aeval_eq_zero_of_mvpoly_matrix_lem_2 hθ hW hPQ h_step_13602 hτ₁ s₁ hx₀

end aux_sym_5167.aux_sym_6953
