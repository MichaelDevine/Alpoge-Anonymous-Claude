module
public import Proofs.MvPolynomial.MvpolyMatrixDet71

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem complex_sum_eq_of_matrix_lem_5 (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : auxDef_8359 g → ℂ, ∑ p, v p • matrixComplexDef_129 p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : auxDef_8359 g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [matrixComplexDef_129, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [matrixComplexDef_129, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [matrixComplexDef_129, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [matrixComplexDef_129, h1, h2]
  · simp

private theorem complex_of_matrix_lem_19 {A B : Matrix (Fin g) (Fin g) ℂ} (hA : AuxNs1421 A)
    (hB : AuxNs1421 B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AuxNs1421 ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold AuxNs1421 at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, aux_sym_4104⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have aux_sym_5060 : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [aux_sym_5060]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (aux_sym_4104.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using aux_sym_4104

private theorem convex_complex_of_matrix_lem_2 (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | AuxNs1421 (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact complex_of_matrix_lem_19 hx hy ha hb hab

private theorem matrix_complex_lem_41 : AuxNs1421 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem complex_deriv_of_matrix_lem_27 (hS : matrixComplexDistDef_4) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : AuxNs1421 (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, AuxNs1421 (τ₀ + z • D)) ∧
      ∀ c : aux_sym_10374 g M,
        DifferentiableAt ℂ (fun z => matrixComplexDef_138 M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, aux_sym_6589⟩ := complex_sum_eq_of_matrix_lem_5 D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have h_step_39849 : ∀ z : ℂ, τ₀ + z • D = matrixComplexSumDef_16 (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • matrixComplexDef_129 p = (z - z₀) • D := by
      rw [← aux_sym_6589, Finset.smul_sum]
      simp [smul_smul]
    unfold matrixComplexSumDef_16
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : auxDef_8359 g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [h_step_39849 z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => matrixComplexDef_138 M (τ₀ + z • D) c) =
        (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← h_step_39849 z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem complex_deriv_of_mvpoly_lem_10 {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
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

theorem aux_lem_7085 : auxDef_7258 := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (aux_sym_10374 g M) ℂ) ∈ mvpolyIdealComplexDef_29 g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : aux_sym_5297 M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ matrixComplexDef_108 g M :=
      ⟨_, matrix_complex_lem_41, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold mvpolyIdealComplexDef_29 at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, h_step_13602, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with h_step_7547
    have hD : D.IsSymm := hτ₁.1.sub h_step_13602.1
    set Ω : Set ℂ := {z : ℂ | AuxNs1421 (τ₀ + z • D)} with h_step_54887
    let F : ℂ → aux_sym_10374 g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * matrixComplexDef_138 M (τ₀ + z • D) c
    have h_step_1280 : ∀ z ∈ Ω, F z ∈ matrixComplexDef_108 g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, aux_sym_5297]⟩
    have h_step_55963 : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((complex_deriv_of_matrix_lem_27 hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (complex_deriv_of_matrix_lem_27 hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [h_step_54887] using h_step_13602
    have h1 : (1 : ℂ) ∈ Ω := by simpa [h_step_54887, h_step_7547] using hτ₁
    have hF0 : F 0 = s₀ • aux_sym_5297 M τ₀ := by funext c; simp [F, aux_sym_5297]
    have aux_sym_2568 : F 1 = s₁ • aux_sym_5297 M τ₁ := by funext c; simp [F, aux_sym_5297, h_step_7547]
    have aux_sym_6647 : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (h_step_1280 z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (complex_deriv_of_mvpoly_lem_10 F (h_step_55963 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have aux_sym_398 : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (aux_sym_6647 z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (complex_deriv_of_mvpoly_lem_10 F (h_step_55963 z hz) Q).differentiableWithinAt
    have aux_sym_3246 := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_complex_of_matrix_lem_2 τ₀ D).isPreconnected h0 aux_sym_398
    simpa [aux_sym_2568] using aux_sym_3246 h1

end aux_sym_5167.aux_sym_6953
