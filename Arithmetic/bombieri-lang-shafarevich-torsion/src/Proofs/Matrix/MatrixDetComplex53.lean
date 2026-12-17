module
public import Proofs.MvPolynomial.MvpolyMatrixDet71

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Filter Topology

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def matrixComplexDerivDef_35 (F : Option ι → (ι → ℂ) → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun s t => t.elim (F s 0) fun p =>
    fderiv ℂ (F s) 0 (Pi.single p 1) / (2 * Real.pi * I)

private def matrixComplexDerivDef_5 (Φ : (ι → ℂ) → ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim 1 fun _ => 0) fun q =>
    p.elim 0 fun p => fderiv ℂ Φ 0 (Pi.single p 1) q

private def matrixComplexDerivDef_26 (S : (ι → ℂ) → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun q p => q.elim (p.elim (S 0) fun p => fderiv ℂ S 0 (Pi.single p 1) /
    (2 * Real.pi * I)) fun q => p.elim 0 fun p => if q = p then S 0 else 0

private lemma sum_eq_lem_846 (v : ι → ℂ) : v = ∑ q, v q • (Pi.single q 1 : ι → ℂ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma eq_of_complex_deriv_lem_12 {G : Option ι → (ι → ℂ) → ℂ} {Φ : (ι → ℂ) → ι → ℂ}
    (h_step_6692 : Φ 0 = 0) (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0) :
    matrixComplexDerivDef_35 G * matrixComplexDerivDef_5 Φ = matrixComplexDerivDef_35 fun s => G s ∘ Φ := by
  ext s t
  cases t with
  | none => simp [matrixComplexDerivDef_35, matrixComplexDerivDef_5, Matrix.mul_apply, Fintype.sum_option, h_step_6692]
  | some p =>
    have h_step_33257 : DifferentiableAt ℂ (G s) (Φ 0) := by rw [h_step_6692]; exact hG s
    simp only [matrixComplexDerivDef_35, matrixComplexDerivDef_5, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      fderiv_comp 0 h_step_33257 hΦ, ContinuousLinearMap.comp_apply, h_step_6692]
    conv_rhs => rw [sum_eq_lem_846 (fderiv ℂ Φ 0 (Pi.single p 1))]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul]
    ring

private lemma of_complex_deriv_lem_28 {F : Option ι → (ι → ℂ) → ℂ} {S : (ι → ℂ) → ℂ}
    (κ : Option ι → ℂ) (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0) :
    matrixComplexDerivDef_35 (fun s t => S t * κ s * F s t) =
      diagonal κ * (matrixComplexDerivDef_35 F * matrixComplexDerivDef_26 S) := by
  ext s t
  rw [diagonal_mul]
  cases t with
  | none =>
    simp [matrixComplexDerivDef_35, matrixComplexDerivDef_26, Matrix.mul_apply, Fintype.sum_option]
    ring
  | some p =>
    have hd : HasFDerivAt (fun t => S t * κ s * F s t)
        ((S 0 * κ s) • fderiv ℂ (F s) 0 + F s 0 • κ s • fderiv ℂ S 0) 0 :=
      (hS.hasFDerivAt.mul_const (κ s)).mul (hF s).hasFDerivAt
    simp only [matrixComplexDerivDef_35, matrixComplexDerivDef_26, Matrix.mul_apply, Fintype.sum_option,
      Matrix.of_apply, Option.elim_none, Option.elim_some, hd.fderiv,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma det_card_eq_of_complex_lem_2 (S : (ι → ℂ) → ℂ) :
    (matrixComplexDerivDef_26 S).det = S 0 ^ Fintype.card ι * S 0 := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ι)]
  have h_step_1782 : reindex (Equiv.optionEquivSumPUnit.{0} ι) (Equiv.optionEquivSumPUnit.{0} ι)
      (matrixComplexDerivDef_26 S) = fromBlocks (diagonal fun _ => S 0) 0
        (Matrix.of fun (_ : Unit) p => fderiv ℂ S 0 (Pi.single p 1) / (2 * Real.pi * I))
        (Matrix.of fun (_ : Unit) (_ : Unit) => S 0) := by
    ext (i | i) (j | j) <;> simp [matrixComplexDerivDef_26, diagonal_apply]
  rw [h_step_1782, det_fromBlocks_zero₁₂, det_diagonal, det_unique]
  simp

private lemma det_card_of_complex_lem {F G : Option ι → (ι → ℂ) → ℂ}
    {Φ : (ι → ℂ) → ι → ℂ} {S : (ι → ℂ) → ℂ} (κ : Option ι → ℂ) (h_step_6692 : Φ 0 = 0)
    (hΦ : DifferentiableAt ℂ Φ 0) (hG : ∀ s, DifferentiableAt ℂ (G s) 0)
    (hF : ∀ s, DifferentiableAt ℂ (F s) 0) (hS : DifferentiableAt ℂ S 0)
    (heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * κ s * F s t) :
    (matrixComplexDerivDef_35 G).det * (matrixComplexDerivDef_5 Φ).det =
      (∏ s, κ s) * (matrixComplexDerivDef_35 F).det * (S 0 ^ Fintype.card ι * S 0) := by
  have h_step_54194 : matrixComplexDerivDef_35 (fun s => G s ∘ Φ) =
      matrixComplexDerivDef_35 (fun s t => S t * κ s * F s t) := by
    ext s t
    cases t with
    | none => simp [matrixComplexDerivDef_35, (heq s).eq_of_nhds]
    | some p =>
      have := (heq s).fderiv_eq (𝕜 := ℂ)
      simp only [matrixComplexDerivDef_35, Matrix.of_apply, Option.elim_some]
      rw [show (G s ∘ Φ) = fun t => G s (Φ t) from rfl, this]
  rw [← det_mul, eq_of_complex_deriv_lem_12 h_step_6692 hΦ hG, h_step_54194, of_complex_deriv_lem_28 κ hF hS,
    det_mul, det_mul, det_diagonal, det_card_eq_of_complex_lem_2, mul_assoc]

end Algebra

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_62 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixComplexSumDef_16 τ 0 = τ := by
  simp [matrixComplexSumDef_16]

private lemma eq_of_matrix_complex_lem_126 (σ : Matrix (Fin g) (Fin g) ℂ) (p : auxDef_8359 g)
    (t : ℂ) : matrixComplexSumDef_16 σ (t • Pi.single p 1) = σ + t • matrixComplexDef_129 p := by
  simp [matrixComplexSumDef_16, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

private lemma aux_lem_25661 {M : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ}
    {c : aux_sym_10374 g M} (p : auxDef_8359 g)
    (hd : DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) c) 0) :
    matrixComplexDerivDef_16 M σ c p = fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) c) 0
      (Pi.single p 1) / (2 * Real.pi * I) := by
  unfold matrixComplexDerivDef_16
  have h_step_55675 : (fun t : ℂ => matrixComplexDef_138 M (σ + t • matrixComplexDef_129 p) c) =
      (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ) := by
    funext t
    simp [eq_of_matrix_complex_lem_126]
  have h_step_39849 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : auxDef_8359 g → ℂ)
  rw [h_step_55675, (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_39849 (by simp)).deriv]

private lemma det_of_matrix_complex_lem_3 {M : ℕ} (σ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (hd : ∀ s, DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) (f s)) 0) :
    auxDef_8630 M σ f =
      (matrixComplexDerivDef_35 fun s t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) (f s)).det := by
  unfold auxDef_8630
  congr 1
  ext s t
  cases t with
  | none => simp [matrixComplexDerivDef_35, eq_of_matrix_complex_lem_62]
  | some p => simp [matrixComplexDerivDef_35, aux_lem_25661 p (hd s)]


private def auxDef_10787 (X : Matrix (Fin g) (Fin g) ℂ) : auxDef_8359 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then X p.1.1 p.1.2 / 2 else X p.1.1 p.1.2

private lemma aux_eq_lem_7637 (p : auxDef_8359 g) (i j : Fin g) :
    matrixComplexDef_129 p i j =
      (if p.1.1 = i ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = i ∧ p.1.1 = j then 1 else 0) := by
  simp [matrixComplexDef_129, Matrix.single_apply]

private lemma eq_of_matrix_complex_lem_36 (σ X : Matrix (Fin g) (Fin g) ℂ) (hX : X.IsSymm) :
    matrixComplexSumDef_16 σ (auxDef_10787 X) = σ + X := by
  ext i j
  simp only [matrixComplexSumDef_16, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    aux_eq_lem_7637, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  congr 1
  have hsub : ∀ p q : auxDef_8359 g, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  rcases lt_trichotomy i j with h | rfl | h
  · have h0 : ∀ p : auxDef_8359 g, (if p.1.2 = i ∧ p.1.1 = j then auxDef_10787 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_single ⟨(i, j), h.le⟩, Finset.sum_eq_zero fun p _ => h0 p]
    · simp [auxDef_10787, h.ne]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(i, j), h.le⟩ h1 h2) hp
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩, Finset.sum_eq_single (f := fun p : auxDef_8359 g =>
      if p.1.2 = i ∧ p.1.1 = i then auxDef_10787 X p else 0) ⟨(i, i), le_rfl⟩]
    · simp [auxDef_10787]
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
  · have h0 : ∀ p : auxDef_8359 g, (if p.1.1 = i ∧ p.1.2 = j then auxDef_10787 X p else 0) = 0 := by
      intro p
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      have hp := p.2
      rw [h1, h2] at hp
      exact absurd hp (not_le.2 h)
    rw [Finset.sum_eq_zero fun p _ => h0 p, Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [auxDef_10787, h.ne, hX.apply i j]
    · rintro p - hp
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (hsub _ ⟨(j, i), h.le⟩ h2 h1) hp
    · simp

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

private lemma complex_deriv_of_matrix_lem_43 {P Q : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (hQ : ∀ i j, DifferentiableAt ℂ (fun t => Q t i j) x) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t * Q t) i j) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hP i k).mul (hQ k j)

private lemma det_complex_of_matrix_lem_11 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) :
    DifferentiableAt ℂ (fun t => (P t).det) x := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i t => P t (σ i) i)
      fun i _ => (hP (σ i) i).hasFDerivAt).differentiableAt.const_mul _

private lemma complex_deriv_of_matrix_lem_13 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x) (h0 : (P x).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => (P t)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((det_complex_of_matrix_lem_11 hP).inv h0).mul (det_complex_of_matrix_lem_11 fun k l => ?_)
  by_cases hk : k = j
  · simp [Matrix.updateRow_apply, hk]
  · simpa [Matrix.updateRow_apply, hk] using hP k l

private lemma complex_deriv_of_matrix_lem_9 {P : E → Matrix (Fin g) (Fin g) ℂ}
    (K L : Matrix (Fin g) (Fin g) ℂ) (hP : ∀ i j, DifferentiableAt ℂ (fun t => P t i j) x)
    (i j : Fin g) : DifferentiableAt ℂ (fun t => (K * P t + L) i j) x := by
  simp only [Matrix.add_apply]
  exact (complex_deriv_of_matrix_lem_43 (P := fun _ => K) (fun _ _ => differentiableAt_const _) hP i
    j).add_const (L i j)

end Entries

private lemma complex_deriv_of_matrix_lem_23 (τ : Matrix (Fin g) (Fin g) ℂ)
    (t₀ : auxDef_8359 g → ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixComplexSumDef_16 τ t i j) t₀ := by
  simp only [matrixComplexSumDef_16, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (differentiableAt_const _).add
    (DifferentiableAt.fun_sum fun p _ => (differentiableAt_apply p t₀).mul_const _)

private lemma complex_deriv_of_matrix_lem_38
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (h0 : (matrixComplexDef_19 γ τ).det ≠ 0) (i j : Fin g) :
    DifferentiableAt ℂ (fun t => matrixComplexDef_22 γ (matrixComplexSumDef_16 τ t) i j) 0 := by
  have hC := complex_deriv_of_matrix_lem_23 τ (0 : auxDef_8359 g → ℂ)
  unfold matrixComplexDef_22 matrixComplexDef_17 matrixComplexDef_19
  refine complex_deriv_of_matrix_lem_43 (complex_deriv_of_matrix_lem_9 _ _ hC)
    (complex_deriv_of_matrix_lem_13 (complex_deriv_of_matrix_lem_9 _ _ hC) ?_) i j
  simpa [eq_of_matrix_complex_lem_62, matrixComplexDef_19] using h0

private def matrixComplexDef_181 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (t : auxDef_8359 g → ℂ) : auxDef_8359 g → ℂ :=
  auxDef_10787 (matrixComplexDef_22 γ (matrixComplexSumDef_16 τ t) - matrixComplexDef_22 γ τ)

private lemma eq_zero_of_matrix_complex_lem_2 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixComplexDef_181 γ τ 0 = 0 := by
  ext p
  simp [matrixComplexDef_181, auxDef_10787, eq_of_matrix_complex_lem_62]

private lemma complex_deriv_of_matrix_lem_15 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (h0 : (matrixComplexDef_19 γ τ).det ≠ 0) :
    DifferentiableAt ℂ (matrixComplexDef_181 γ τ) 0 := by
  refine differentiableAt_pi.2 fun p => ?_
  have hE := complex_deriv_of_matrix_lem_38 γ τ h0 p.1.1 p.1.2
  by_cases hp : p.1.1 = p.1.2
  · simp only [matrixComplexDef_181, auxDef_10787, hp, ↓reduceIte, Matrix.sub_apply] at hE ⊢
    simp only [div_eq_mul_inv]
    exact (hE.sub_const _).mul_const _
  · simp only [matrixComplexDef_181, auxDef_10787, hp, ↓reduceIte, Matrix.sub_apply]
    exact hE.sub_const _

private lemma complex_deriv_of_matrix_lem_30 (hS : matrixComplexDistDef_4) {M : ℕ}
    {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : AuxNs1421 σ) (c : aux_sym_10374 g M) :
    DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) c) 0 := by
  obtain ⟨ε, hε, -, hd⟩ := hS g M σ hσ
  exact ((hd c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero

theorem aux_lem_27182 : auxDef_3796 := by
  intro h_step_16885 h_step_47995 h_step_35302 g M hM γ hγ τ hτ ⟨f, hf⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨f, by rwa [Subsingleton.elim (matrixComplexDef_22 γ τ) τ]⟩
  obtain ⟨π, ζ, hζ, -, hθ⟩ := h_step_47995 g M hM γ hγ
  have h_step_52482 : 0 < M := ((f none).1 ⟨0, hg⟩).pos
  have aux_sym_4691 : ∀ c, ζ c ≠ 0 := fun c h => by
    have := hζ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_step_54337 : ∀ τ', AuxNs1421 τ' → ∃ s : ℂ, s ≠ 0 ∧ ∀ c,
      matrixComplexDef_138 M (matrixComplexDef_22 γ τ') (π c) = s * ζ c * matrixComplexDef_138 M τ' c := by
    intro τ' hτ'
    obtain ⟨s, A, N, hs, -, h⟩ := hθ τ' hτ'
    exact ⟨s, hs, fun c => by simpa [matrixComplexDef_138] using h 0 c⟩
  obtain ⟨hden, h_step_15608, -⟩ := h_step_16885 g γ hγ τ hτ
  obtain ⟨ε, hε, h_step_52392, -⟩ := h_step_35302 g M τ hτ
  set Φ := matrixComplexDef_181 γ τ with h_step_8332
  set F : Option (auxDef_8359 g) → (auxDef_8359 g → ℂ) → ℂ :=
    fun s t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) (f s) with h_step_29193
  set G : Option (auxDef_8359 g) → (auxDef_8359 g → ℂ) → ℂ :=
    fun s u => matrixComplexDef_138 M (matrixComplexSumDef_16 (matrixComplexDef_22 γ τ) u) ((π ∘ f) s) with h_step_15761
  have hF : ∀ s, DifferentiableAt ℂ (F s) 0 :=
    fun s => complex_deriv_of_matrix_lem_30 h_step_35302 hτ (f s)
  have hG : ∀ s, DifferentiableAt ℂ (G s) 0 :=
    fun s => complex_deriv_of_matrix_lem_30 h_step_35302 h_step_15608 (π (f s))
  have h_step_6692 : Φ 0 = 0 := eq_zero_of_matrix_complex_lem_2 γ τ
  have hΦ : DifferentiableAt ℂ Φ 0 := complex_deriv_of_matrix_lem_15 γ τ hden.ne_zero
  have h_step_42453 : ∀ᶠ t in 𝓝 (0 : auxDef_8359 g → ℂ), AuxNs1421 (matrixComplexSumDef_16 τ t) :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun t ht => h_step_52392 t (by simpa using ht)⟩
  have h_step_206 : ∀ᶠ t in 𝓝 (0 : auxDef_8359 g → ℂ),
      matrixComplexSumDef_16 (matrixComplexDef_22 γ τ) (Φ t) = matrixComplexDef_22 γ (matrixComplexSumDef_16 τ t) := by
    filter_upwards [h_step_42453] with t ht
    rw [h_step_8332, matrixComplexDef_181, eq_of_matrix_complex_lem_36 _ _
      (((h_step_16885 g γ hγ _ ht).2.1.1).sub h_step_15608.1), add_sub_cancel]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, matrixComplexDef_138 M τ (f s₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (det_eq_zero_of_column_eq_zero none fun s => by simp [h s])
  have hF0 : F s₀ 0 ≠ 0 := by simpa [h_step_29193, eq_of_matrix_complex_lem_62] using hs₀
  have h_step_5222 : ∀ᶠ t in 𝓝 (0 : auxDef_8359 g → ℂ), F s₀ t ≠ 0 :=
    (hF s₀).continuousAt.eventually_ne hF0
  set S : (auxDef_8359 g → ℂ) → ℂ := fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹ with h_step_38171
  have h_step_33257 : DifferentiableAt ℂ (G s₀) (Φ 0) := by rw [h_step_6692]; exact hG s₀
  have hS : DifferentiableAt ℂ S 0 := by
    show DifferentiableAt ℂ (fun t => G s₀ (Φ t) * (ζ (f s₀) * F s₀ t)⁻¹) 0
    exact (DifferentiableAt.comp (x := 0) h_step_33257 hΦ).mul
      (((hF s₀).const_mul _).inv (mul_ne_zero (aux_sym_4691 _) hF0))
  have heq : ∀ s, (fun t => G s (Φ t)) =ᶠ[𝓝 0] fun t => S t * ζ (f s) * F s t := by
    intro s
    filter_upwards [h_step_42453, h_step_206, h_step_5222] with t ht hc aux_sym_8036
    obtain ⟨σ, -, hσ⟩ := h_step_54337 _ ht
    simp only [h_step_15761, h_step_38171, h_step_29193, hc, Function.comp_apply, hσ] at aux_sym_8036 ⊢
    field_simp [aux_sym_4691 (f s₀)]
  have hS0 : S 0 ≠ 0 := by
    obtain ⟨σ, h_step_41279, hσ⟩ := h_step_54337 τ hτ
    simp only [h_step_38171, h_step_15761, h_step_29193, h_step_6692, eq_of_matrix_complex_lem_62, Function.comp_apply, hσ] at hF0 ⊢
    simp [h_step_41279, aux_sym_4691 (f s₀), hF0]
  have key := det_card_of_complex_lem (fun s => ζ (f s)) h_step_6692 hΦ hG hF hS heq
  refine ⟨π ∘ f, fun h => ?_⟩
  rw [det_of_matrix_complex_lem_3 _ _ hG] at h
  rw [← det_of_matrix_complex_lem_3 _ _ hF] at key
  rw [h, zero_mul] at key
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => aux_sym_4691 _) hf)
    (mul_ne_zero (pow_ne_zero _ hS0) hS0) key.symm

end aux_sym_5167.aux_sym_6953
