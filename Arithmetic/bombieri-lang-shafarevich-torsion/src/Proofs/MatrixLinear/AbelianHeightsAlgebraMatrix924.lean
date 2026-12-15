module
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def matrixDef_924 (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def matrixDerivDef (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def matrixDerivSumDef (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma submodule_sum_le_lem_10 (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma matrix_linear_eq_of_diff_lem_6 {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (h_step_hyp_7622 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    matrixDef_924 G * matrixDerivDef Φ = matrixDef_924 fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [matrixDef_924, matrixDerivDef, Matrix.mul_apply, Fintype.sum_option, h_step_hyp_7622]
  | some p =>
    have h_diff_hyp_56 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [h_step_hyp_7622]; exact hG s
    simp only [matrixDef_924, matrixDerivDef, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 h_diff_hyp_56 hΦ, ContinuousLinearMap.comp_apply, h_step_hyp_7622]
    conv_rhs => rw [submodule_sum_le_lem_10 (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma matrix_linear_eq_of_diff_lem_10 {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    matrixDef_924 (fun s t => S t * κ s * F s t) =
      diagonal κ * (matrixDef_924 F * matrixDerivSumDef S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [matrixDef_924, matrixDerivSumDef, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [matrixDef_924, matrixDerivSumDef, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma det_card_eq_lem_10 (S : (ι → ℂ) → ℂ) :
    (matrixDerivSumDef S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have h_sum_hyp_6 : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (matrixDerivSumDef S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [matrixDerivSumDef, diagonal_apply]
  rw [h_sum_hyp_6, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma det_card_eq_of_diff_lem {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (h_step_hyp_7622 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (matrixDef_924 G).det * (matrixDerivDef Φ).det =
      (∏ s, κ s) * (matrixDef_924 F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have h_integral_hyp_50 : matrixDef_924 (fun s => G s ∘ Φ) =
      matrixDef_924 (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [matrixDef_924, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [matrixDef_924, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, matrix_linear_eq_of_diff_lem_6 h_step_hyp_7622 hΦ hG, h_integral_hyp_50, matrix_linear_eq_of_diff_lem_10 κ hF hS,
    det_mul, det_mul, det_diagonal, det_card_eq_lem_10, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma mvpoly_poly_eq_of_matrix_lem_6 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixSumMatrixDef_22 τ 0 = τ := by
  simp [matrixSumMatrixDef_22]

private lemma matrix_linear_eq_of_matrix_lem_586 (σ : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g)
    (t : ℂ) : matrixSumMatrixDef_22 σ (t • Pi.single p 1) = σ + t • matrixDef_632 p := by
  simp [matrixSumMatrixDef_22, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma core_arithmetic_eq_lem_19788 {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : CoreArithmeticNs3768 g M} (p : matrixDef_580 g)
    (hd : DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) c) 0) :
    matrixDef_464 M σ c p = fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold matrixDef_464
  have h_eq_hyp_9734 : (fun t : ℂ => matrixDef_668 M (σ + t • matrixDef_632 p) c) =
      (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ) := by
    funext t
    simp [matrix_linear_eq_of_matrix_lem_586]
  have h_step_hyp_45128 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : matrixDef_580 g → ℂ)
  rw [h_eq_hyp_9734, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_hyp_45128 (by simp)).deriv]

private lemma det_eq_of_diff_matrix_lem {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) (f s)) 0) :
    matrixDetMatrixDef_8 M σ f =
      (matrixDef_924 fun s t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) (f s)).det := by
  unfold matrixDetMatrixDef_8
  congr 1
  ext s t
  cases t with
  | none => simp [matrixDef_924, mvpoly_poly_eq_of_matrix_lem_6]
  | some p => simp [matrixDef_924, core_arithmetic_eq_lem_19788 p (hd s)]


private def matrixDef_748 (X : Matrix (Fin g) (Fin g) ℂ) : matrixDef_580 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma matrix_linear_eq_lem_6528 (p : matrixDef_580 g) (i j : Fin g) :
    matrixDef_632 p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [matrixDef_632, Matrix.single_apply]

private lemma matrix_linear_eq_of_matrix_lem_190 (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    matrixSumMatrixDef_22 σ (matrixDef_748 X) = σ + X := by
  ext i j
  simp only [matrixSumMatrixDef_22, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    matrix_linear_eq_lem_6528, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : matrixDef_580 g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : matrixDef_580 g, (if p.1.2 = i ∧ p.1.1 = j then matrixDef_748 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [matrixDef_748, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : matrixDef_580 g =>
      if p.1.2 = i ∧ p.1.1 = i then matrixDef_748 X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [matrixDef_748]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h2 h1) hp
    · simp
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, i), le_rfl⟩ h1 h2) hp
    · simp
  · have h0 : ∀ p : matrixDef_580 g, (if p.1.1 = i ∧ p.1.2 = j then matrixDef_748 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [matrixDef_748, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma diff_eq_of_matrix_lem_36 {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma diff_det_eq_of_matrix_lem_8 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma diff_eq_of_matrix_lem_12 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((diff_det_eq_of_matrix_lem_8 hP).inv h0).mul (diff_det_eq_of_matrix_lem_8 fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma diff_eq_of_matrix_lem_8 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (diff_eq_of_matrix_lem_36 (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma diff_eq_of_matrix_lem_20 (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : matrixDef_580 g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixSumMatrixDef_22 τ t i j) t₀ := by
  simp only [matrixSumMatrixDef_22, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma diff_eq_of_matrix_det_lem_2
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (matrixMatrixDef_46 γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixMatrixDef_50 γ (matrixSumMatrixDef_22 τ t) i j) 0 := by
  have hC := diff_eq_of_matrix_lem_20 τ (0 : matrixDef_580 g → ℂ)
  unfold matrixMatrixDef_50 matrixMatrixDef_42 matrixMatrixDef_46
  refine diff_eq_of_matrix_lem_36 (diff_eq_of_matrix_lem_8 _ _ hC)
    (diff_eq_of_matrix_lem_12 (diff_eq_of_matrix_lem_8 _ _ hC) ?_) i j
  simpa [mvpoly_poly_eq_of_matrix_lem_6, matrixMatrixDef_46] using h0

private def matrixDef_830 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : matrixDef_580 g → ℂ) : matrixDef_580 g → ℂ :=
  matrixDef_748 (matrixMatrixDef_50 γ (matrixSumMatrixDef_22 τ t) - matrixMatrixDef_50 γ τ)

private lemma matrix_linear_eq_zero_of_matrix_lem_14 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixDef_830 γ τ 0 = 0 := by
  ext p
  simp [matrixDef_830, matrixDef_748, mvpoly_poly_eq_of_matrix_lem_6]

private lemma diff_prop_of_matrix_det_lem (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (matrixMatrixDef_46 γ τ).det ≠ 0) :
    DifferentiableAt ℂ (matrixDef_830 γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := diff_eq_of_matrix_det_lem_2 γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [matrixDef_830, matrixDef_748, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [matrixDef_830, matrixDef_748, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma diff_eq_of_matrix_lem_26 (hS : IsMatrixNormExistsPred6) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel σ) (c : CoreArithmeticNs3768 g M) :
    DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem abs_eq_lem_1252 : IsPolynomialRingsEqPred390 := by
  intro h_step_hyp_19088 h_step_hyp_54214 h_step_hyp_40010 g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (matrixMatrixDef_50 γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := h_step_hyp_54214 g M hM γ hγ
  have h_lt_hyp_2154 : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have prop_fld_972 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_ne_zero_hyp_2022 : ∀ τ', Siegel τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      matrixDef_668 M (matrixMatrixDef_50 γ τ') (π c) = s * ζ c * matrixDef_668 M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [matrixDef_668] using h 0 c⟩
  obtain ⟨hden, h_step_hyp_17702, -⟩ := h_step_hyp_19088 g γ hγ τ hτ
  obtain ⟨ε, hε, h_le_hyp_14482, -⟩ := h_step_hyp_40010 g M τ hτ
  set Φ := matrixDef_830 γ τ with h_step_hyp_9482
  set F : Option (matrixDef_580 g) → (matrixDef_580 g → ℂ) → ℂ :=
    fun s t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) (f s) with h_step_hyp_33128
  set G : Option (matrixDef_580 g) → (matrixDef_580 g → ℂ) → ℂ :=
    fun s u => matrixDef_668 M (matrixSumMatrixDef_22 (matrixMatrixDef_50 γ τ) u) ((π ∘ f) s) with h_step_hyp_17858
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => diff_eq_of_matrix_lem_26 h_step_hyp_40010 hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => diff_eq_of_matrix_lem_26 h_step_hyp_40010 h_step_hyp_17702 (π (f s))
  have h_step_hyp_7622 : Φ 0 = 0 := matrix_linear_eq_zero_of_matrix_lem_14 γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := diff_prop_of_matrix_det_lem γ τ hden.ne_zero
  have h_step_hyp_47996 : ∀ᶠ t in 𝓝 (0 : matrixDef_580 g → ℂ), Siegel (matrixSumMatrixDef_22 τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => h_le_hyp_14482 t (by simpa using ht)⟩
  have h_step_hyp_260 : ∀ᶠ t in 𝓝 (0 : matrixDef_580 g → ℂ),
      matrixSumMatrixDef_22 (matrixMatrixDef_50 γ τ) (Φ t) = matrixMatrixDef_50 γ (matrixSumMatrixDef_22 τ t) := by
    filter_upwards [h_step_hyp_47996] with t ht
    rw [h_step_hyp_9482, matrixDef_830, matrix_linear_eq_of_matrix_lem_190 _ _
      (((h_step_hyp_19088 g γ hγ _ ht).2.1.1).sub h_step_hyp_17702.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, matrixDef_668 M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [h_step_hyp_33128, mvpoly_poly_eq_of_matrix_lem_6] using hs₀
  have h_eventually_hyp_20 : ∀ᶠ t in 𝓝 (0 : matrixDef_580 g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (matrixDef_580 g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with h_step_hyp_43226
  have h_diff_hyp_56 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [h_step_hyp_7622]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) h_diff_hyp_56 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (prop_fld_972 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [h_step_hyp_47996, h_step_hyp_260, h_eventually_hyp_20] with t ht hc coeff_ne_zero_of_val_lem
    obtain ⟨σ, -, hσ⟩ := h_ne_zero_hyp_2022 _ ht
    simp only [h_step_hyp_17858, h_step_hyp_43226, h_step_hyp_33128, hc, Function.comp_apply, hσ] at coeff_ne_zero_of_val_lem ⊢
    field_simp [prop_fld_972 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, h_le_hyp_11494, hσ⟩ := h_ne_zero_hyp_2022 τ hτ
    simp only [h_step_hyp_43226, h_step_hyp_17858, h_step_hyp_33128, h_step_hyp_7622, mvpoly_poly_eq_of_matrix_lem_6, Function.comp_apply, hσ] at hF0 ⊢
    simp [h_le_hyp_11494, prop_fld_972 (f s₀), hF0]
  have key := det_card_eq_of_diff_lem (fun s => ζ (f s)) h_step_hyp_7622 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [det_eq_of_diff_matrix_lem _ _ hG] at h
  rw [← det_eq_of_diff_matrix_lem _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => prop_fld_972 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end Arithmetic2.AbelianHeights
