module
public import Proofs.Integration.IntegralMvpolyMatrix

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Filter Topology

variable {g : ℕ}

private def complexDef_128 (p : auxDef_8359 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def matrixComplexDef_194 (p : auxDef_8359 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  complexDef_128 p * X p.1.1 p.1.2

private lemma sum_eq_of_matrix_complex_lem_16 {ι : Type} (s : Finset ι) (p : auxDef_8359 g) (c : ι → ℂ)
    (X : ι → Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_194 p (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * matrixComplexDef_194 p (X i) := by
  simp only [matrixComplexDef_194, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma aux_eq_lem_12261 (p q : auxDef_8359 g) :
    matrixComplexDef_194 p (matrixComplexDef_129 q) = if p = q then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [matrixComplexDef_194, complexDef_128, matrixComplexDef_129, Matrix.add_apply, Matrix.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h : c = d
    · subst h; norm_num
    · simp [h, Ne.symm h]
  · have h2 : ¬ (a = c ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h3 : d = a ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h3
      have : c = d := le_antisymm hcd hab
      subst this; simp at h1
    · simp [h1, h2, h3]

private lemma sum_eq_of_matrix_complex_lem_31 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : auxDef_8359 g, matrixComplexDef_194 p X • matrixComplexDef_129 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : auxDef_8359 g)]
  · simp only [Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply, Matrix.single_apply,
      matrixComplexDef_194, complexDef_128, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ aux_sym_8036
    simp only [Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact aux_sym_8036 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact aux_sym_8036 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private def matrixComplexDef_100 (P : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (auxDef_8359 g) (auxDef_8359 g) ℂ :=
  Matrix.of fun p q => matrixComplexDef_194 p (P * matrixComplexDef_129 q * Pᵀ)

private lemma aux_lem_32004 (p : auxDef_8359 g) : (matrixComplexDef_129 p).IsSymm := by
  simp [Matrix.IsSymm, matrixComplexDef_129, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma of_matrix_complex_lem_131 (P : Matrix (Fin g) (Fin g) ℂ) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : (P * X * Pᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, hX.eq, Matrix.mul_assoc]

private lemma eq_of_matrix_complex_lem_109 (P Q : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_100 (P * Q) = matrixComplexDef_100 P * matrixComplexDef_100 Q := by
  ext p q
  have hQ := sum_eq_of_matrix_complex_lem_31 (of_matrix_complex_lem_131 Q (aux_lem_32004 q))
  have : P * Q * matrixComplexDef_129 q * (P * Q)ᵀ = P * (Q * matrixComplexDef_129 q * Qᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [matrixComplexDef_100, Matrix.of_apply, Matrix.mul_apply]
  rw [this]
  calc matrixComplexDef_194 p (P * (Q * matrixComplexDef_129 q * Qᵀ) * Pᵀ)
      = matrixComplexDef_194 p (∑ r, matrixComplexDef_194 r (Q * matrixComplexDef_129 q * Qᵀ) •
          (P * matrixComplexDef_129 r * Pᵀ)) := by
        congr 1
        conv_lhs => rw [← hQ]
        simp [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [sum_eq_of_matrix_complex_lem_16]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma matrix_complex_eq_lem_38 : matrixComplexDef_100 (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext p q
  simp [matrixComplexDef_100, aux_eq_lem_12261, Matrix.one_apply]

private lemma eq_of_complex_lem_818 (d : Fin g → ℂ) :
    matrixComplexDef_100 (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext p q
  have := aux_eq_lem_12261 p q
  simp only [matrixComplexDef_194] at this
  simp only [matrixComplexDef_100, Matrix.of_apply, matrixComplexDef_194, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  calc complexDef_128 p * (d p.1.1 * matrixComplexDef_129 q p.1.1 p.1.2 * d p.1.2)
      = d p.1.1 * d p.1.2 * (complexDef_128 p * matrixComplexDef_129 q p.1.1 p.1.2) := by ring
    _ = _ := by rw [this]; split_ifs <;> simp_all

private lemma det_eq_of_complex_lem_10 {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (matrixComplexDef_100 (transvection i j c)).det = 1 := by
  let D : ℂ → ℂ := fun c => (matrixComplexDef_100 (transvection i j c)).det
  let Λ : Matrix (Fin g) (Fin g) ℂ := diagonal fun k => if k = i then 2 else 1
  have hcomm : Λ * transvection i j c = transvection i j (2 * c) * Λ := by
    ext a b
    simp only [Λ, transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · simp only [h1, ite_false, add_zero]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
  have hΛ : (matrixComplexDef_100 Λ).det ≠ 0 := by
    rw [eq_of_complex_lem_818, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
      · split_ifs <;> norm_num
  have h2 : D (2 * c) = D c := by
    have := congr_arg (fun M => (matrixComplexDef_100 M).det) hcomm
    simp only [eq_of_matrix_complex_lem_109, det_mul] at this
    exact (mul_left_cancel₀ hΛ (this.trans (mul_comm _ _))).symm
  have hsq : D (2 * c) = D c * D c := by
    simp only [D, ← det_mul, ← eq_of_matrix_complex_lem_109, transvection_mul_transvection_same i j hij, two_mul]
  have hinv : D c * D (-c) = 1 := by
    simp only [D, ← det_mul, ← eq_of_matrix_complex_lem_109, transvection_mul_transvection_same i j hij,
      add_neg_cancel, transvection_zero, matrix_complex_eq_lem_38, det_one]
  have aux_sym_8036 : D c ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have : D c * D c = D c * 1 := by rw [← hsq, h2, mul_one]
  exact mul_left_cancel₀ aux_sym_8036 this

private lemma prod_eq_of_complex_lem_6 (d : Fin g → ℂ) :
    ∏ p : auxDef_8359 g, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (g + 1) := by
  rw [Finset.prod_mul_distrib]
  have hs : ∀ x : Fin g × Fin g, x ∈ Finset.univ.filter (fun x : Fin g × Fin g => x.1 ≤ x.2) ↔
      x.1 ≤ x.2 := by simp
  have h1 : ∏ p : auxDef_8359 g, d p.1.1 = ∏ i, d i ^ (g - i : ℕ) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => i ≤ k) = Finset.Ici i by ext; simp, Fin.card_Ici]
  have h2 : ∏ p : auxDef_8359 g, d p.1.2 = ∏ i, d i ^ ((i : ℕ) + 1) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.2), Finset.prod_filter, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => k ≤ i) = Finset.Iic i by ext; simp, Fin.card_Iic]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  have := i.isLt
  omega

private lemma card_eq_lem_173 : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := by
    intro b
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun k : Fin g => k ≤ b) = Finset.Iic b by ext; simp,
      Fin.card_Iic]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) g]
  have := Finset.sum_range_succ' (fun i : ℕ => i) g
  rw [Finset.sum_range_id] at this
  simp only [add_zero, Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

private lemma det_eq_of_matrix_complex_lem_24 (P : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_100 P).det = P.det ^ (g + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (matrixComplexDef_100 M).det = M.det ^ (g + 1)) P ?_ ?_ ?_
  · intro d _
    rw [eq_of_complex_lem_818, det_diagonal, det_diagonal, prod_eq_of_complex_lem_6]
  · intro t
    show (matrixComplexDef_100 (transvection t.i t.j t.c)).det = (transvection t.i t.j t.c).det ^ (g + 1)
    rw [det_eq_of_complex_lem_10 t.hij, det_transvection_of_ne _ _ t.hij, one_pow]
  · intro A B hA hB
    rw [eq_of_matrix_complex_lem_109, det_mul, det_mul, hA, hB, mul_pow]

private lemma eventually_nhds_ne_zero_of_matrix_lem {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∀ᶠ Z in 𝓝 Y, ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Z *ᵥ x := by
  have hF : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hK := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := Y) (P := fun Z x => 0 < x ⬝ᵥ Z *ᵥ x) fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ Y *ᵥ x := by simpa using hY.dotProduct_mulVec_pos hx0
      exact (hF.tendsto (Y, x)).eventually (lt_mem_nhds this)
  filter_upwards [hK] with Z aux_sym_5944 x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := aux_sym_5944 _ hu
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma complex_of_matrix_lem_39 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hX.apply i j]

private lemma mem_of_matrix_complex_lem_2 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : AuxNs1421 σ) :
    σ ∈ matrixComplexDef_18 g := by
  have h : (σ + σᵀ).map Complex.im = (2 : ℝ) • σ.map Complex.im := by
    rw [hσ.1.eq]; ext i j; simp [two_mul]
  show ((σ + σᵀ).map Complex.im).PosDef
  rw [h]
  exact hσ.2.smul (by norm_num)

private lemma matrix_complex_mem_lem_7 {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ matrixComplexDef_18 g) :
    {x : Fin g → Fin g → ℂ | Matrix.of x ∈ matrixComplexDef_18 g} ∈ 𝓝 (Matrix.of.symm σ) := by
  let F : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℝ :=
    fun x => (Matrix.of x + (Matrix.of x)ᵀ).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have := (hF.tendsto (Matrix.of.symm σ)).eventually (eventually_nhds_ne_zero_of_matrix_lem hσ)
  filter_upwards [this] with x hx
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (complex_of_matrix_lem_39 (Matrix.isSymm_add_transpose_self _)) fun v aux_sym_6589 => by simpa using hx v aux_sym_6589

private lemma complex_eventually_of_matrix_lem_2 {τ E : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (hE : E.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, AuxNs1421 (τ + t • E) := by
  let F : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (τ + t • E).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = τ.map Complex.im := by simp [F]
  have hT := hF.tendsto 0
  rw [h0] at hT
  filter_upwards [hT.eventually (eventually_nhds_ne_zero_of_matrix_lem hτ.2)] with t ht
  have hS : (τ + t • E).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hτ.1.eq, hE.eq]
  exact ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos (complex_of_matrix_lem_39 hS)
    fun v aux_sym_6589 => by simpa using ht v aux_sym_6589⟩

private lemma complex_deriv_of_matrix_lem_34 {B₀ B₁ : Matrix (Fin g) (Fin g) ℂ} (h : B₀.det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) 0 := by
  let B : Matrix (Fin g) (Fin g) (Polynomial ℂ) :=
    B₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B₁.map Polynomial.C
  have hB : ∀ t : ℂ, (Polynomial.evalRingHom t).mapMatrix B = B₀ + t • B₁ := by
    intro t; ext a b; simp [B]; ring
  have aux_sym_6395 : ∀ t : ℂ, (B₀ + t • B₁).det = B.det.eval t := by
    intro t; rw [← hB t, ← RingHom.map_det]; rfl
  have hadj : ∀ t : ℂ, (B₀ + t • B₁).adjugate i j = (B.adjugate i j).eval t := by
    intro t; rw [← hB t, ← RingHom.map_adjugate]; rfl
  have : (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) =
      fun t => (B.det.eval t)⁻¹ * (B.adjugate i j).eval t := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', aux_sym_6395, hadj]
  rw [this]
  refine ((B.det.differentiableAt (x := (0 : ℂ))).inv ?_).mul
    ((B.adjugate i j).differentiableAt (x := (0 : ℂ)))
  rw [← aux_sym_6395]
  simpa using h

private lemma matrix_deriv_of_complex_lem {F G : ℂ → Matrix (Fin g) (Fin g) ℂ}
    {F' G' : Matrix (Fin g) (Fin g) ℂ}
    (hF : HasDerivAt (fun t => Matrix.of.symm (F t)) (Matrix.of.symm F') 0)
    (hG : HasDerivAt (fun t => Matrix.of.symm (G t)) (Matrix.of.symm G') 0) :
    HasDerivAt (fun t => Matrix.of.symm (F t * G t)) (Matrix.of.symm (F' * G 0 + F 0 * G')) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF i) k
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hG k) j
  simp only [Matrix.of_symm_apply] at h1 h2
  exact h1.mul h2

private lemma matrix_complex_of_det_lem_4 {τ C E A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hC : C.IsSymm) (h_step_53407 : A = C * τ + 1) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm ((τ + t • E) * (C * (τ + t • E) + 1)⁻¹))
      (Matrix.of.symm ((A⁻¹)ᵀ * E * A⁻¹)) 0 := by
  have h_step_1139 : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hR : ∀ t : ℂ, C * (τ + t • E) + 1 = A + t • (C * E) := by
    intro t; rw [h_step_53407, Matrix.mul_add, Matrix.mul_smul]; abel
  let ψ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => (τ + t • E) * (C * (τ + t • E) + 1)⁻¹
  have hdiff : DifferentiableAt ℂ (fun t => Matrix.of.symm (ψ t)) 0 := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [ψ, hR, Matrix.of_symm_apply, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (τ + t • E) i k) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact h1.mul (complex_deriv_of_matrix_lem_34 hA k j)
  have hψ' : HasDerivAt (fun t => Matrix.of.symm (ψ t))
      (Matrix.of.symm (Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0))) 0 :=
    hdiff.hasDerivAt
  set X := Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0) with h_step_47152
  have h_step_29834 : HasDerivAt (fun t : ℂ => Matrix.of.symm (C * (τ + t • E) + 1))
      (Matrix.of.symm (C * E)) 0 := by
    simp only [hR]
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm (C * E))).const_add
      (Matrix.of.symm A)
    rw [one_smul] at this
    exact this
  have aux_sym_8200 := matrix_deriv_of_complex_lem hψ' h_step_29834
  have hc : Continuous fun t : ℂ => (C * (τ + t • E) + 1).det := by
    simp only [hR]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have aux_sym_398 : (fun t => Matrix.of.symm (ψ t * (C * (τ + t • E) + 1))) =ᶠ[𝓝 0]
      fun t => Matrix.of.symm (τ + t • E) := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa [← h_step_53407] using hA)] with t ht
    simp only [ψ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht),
      Matrix.mul_one]
  have h_step_39849 : HasDerivAt (fun t : ℂ => Matrix.of.symm (τ + t • E)) (Matrix.of.symm E) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm τ)
    rw [one_smul] at this
    exact this
  have h_step_2030 := aux_sym_8200.unique (h_step_39849.congr_of_eventuallyEq aux_sym_398)
  have hX : X * A + τ * A⁻¹ * (C * E) = E := by
    have := Matrix.of.symm.injective h_step_2030
    simpa [ψ, ← h_step_53407] using this
  have hT : (A⁻¹)ᵀ = 1 - τ * A⁻¹ * C := by
    rw [Matrix.transpose_nonsing_inv]
    have h_step_4202 : Aᵀ = τ * C + 1 := by
      rw [h_step_53407]; simp [Matrix.transpose_add, Matrix.transpose_mul, hτ.eq, hC.eq]
    rw [h_step_4202]
    refine Matrix.inv_eq_left_inv ?_
    have key : τ * A⁻¹ * C * (τ * C + 1) = τ * C := by
      calc τ * A⁻¹ * C * (τ * C + 1) = τ * (A⁻¹ * (C * τ + 1)) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
        _ = τ * C := by rw [← h_step_53407, Matrix.nonsing_inv_mul _ h_step_1139, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, key, add_sub_cancel_left]
  have h_step_53184 : X = (A⁻¹)ᵀ * E * A⁻¹ := by
    calc X = X * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_step_1139, Matrix.mul_one]
      _ = (E - τ * A⁻¹ * (C * E)) * A⁻¹ := by rw [eq_sub_of_add_eq hX]
      _ = (A⁻¹)ᵀ * E * A⁻¹ := by
          rw [hT]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [← h_step_53184]
  exact hψ'

private def matrixComplexOptionDef_9 {n : Type} (a : ℂ) (u : n → ℂ) (B : Matrix n n ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun x y => x.elim (y.elim a u) fun p => y.elim 0 fun q => B p q

private lemma det_eq_of_matrix_complex_lem_12 {n : Type} [Fintype n] [DecidableEq n] (a : ℂ) (u : n → ℂ)
    (B : Matrix n n ℂ) : (matrixComplexOptionDef_9 a u B).det = a * B.det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} n)]
  have : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} n) (Equiv.optionEquivSumPUnit.{0} n)
      (matrixComplexOptionDef_9 a u B) =
      Matrix.fromBlocks B 0 (Matrix.of fun _ q => u q) (Matrix.of fun _ _ => a) := by
    ext (x | x) (y | y) <;> simp [matrixComplexOptionDef_9]
  rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  rfl

private def matrixComplexDef_96 (M : ℕ) (c : aux_sym_10374 g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  matrixComplexDef_138 M (Matrix.of x) c

private lemma matrix_complex_lem (h_step_3579 : mvpolyMatrixComplexDef_2)
    (h_step_10585 : matrixComplexDef_187) {M : ℕ} (c : aux_sym_10374 g M) {σ : Matrix (Fin g) (Fin g) ℂ}
    (hσ : σ ∈ matrixComplexDef_18 g) : DifferentiableAt ℂ (matrixComplexDef_96 M c) (Matrix.of.symm σ) := by
  have h : matrixComplexDef_96 M c = fun x => mvpolyMatrixComplexDef_55 M 1 (Matrix.of x) c := by
    funext x; exact (h_step_10585 g M (Matrix.of x) c).1
  rw [h]
  exact ((h_step_3579 g M 1 c).2.2.1).differentiableAt (matrix_complex_mem_lem_7 hσ)

private lemma deriv_of_complex_lem_21 (σ E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (σ + t • E)) (Matrix.of.symm E) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm σ)
  rw [one_smul] at this
  exact this

private lemma matrix_complex_lem_34 (h_step_3579 : mvpolyMatrixComplexDef_2) (h_step_10585 : matrixComplexDef_187)
    {M : ℕ} (c : aux_sym_10374 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ matrixComplexDef_18 g)
    (E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => matrixComplexDef_138 M (σ + t • E) c)
      (fderiv ℂ (matrixComplexDef_96 M c) (Matrix.of.symm σ) (Matrix.of.symm E)) 0 :=
  (matrix_complex_lem h_step_3579 h_step_10585 c hσ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (deriv_of_complex_lem_21 σ E) (by ext; simp)

private lemma aux_lem_25661 (h_step_3579 : mvpolyMatrixComplexDef_2) (h_step_10585 : matrixComplexDef_187)
    {M : ℕ} (c : aux_sym_10374 g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ matrixComplexDef_18 g)
    (p : auxDef_8359 g) : matrixComplexDerivDef_16 M σ c p =
      fderiv ℂ (matrixComplexDef_96 M c) (Matrix.of.symm σ) (Matrix.of.symm (matrixComplexDef_129 p)) /
        (2 * Real.pi * I) := by
  unfold matrixComplexDerivDef_16
  rw [(matrix_complex_lem_34 h_step_3579 h_step_10585 c hσ _).deriv]

private lemma matrix_sum_of_complex_lem_2 (F : (Fin g → Fin g → ℂ) →L[ℂ] ℂ) {Y : Matrix (Fin g) (Fin g) ℂ}
    (hY : Y.IsSymm) : F (Matrix.of.symm Y) =
      ∑ p, matrixComplexDef_194 p Y * F (Matrix.of.symm (matrixComplexDef_129 p)) := by
  conv_lhs => rw [← sum_eq_of_matrix_complex_lem_31 hY]
  have : Matrix.of.symm (∑ p, matrixComplexDef_194 p Y • matrixComplexDef_129 p) =
      ∑ p, matrixComplexDef_194 p Y • Matrix.of.symm (matrixComplexDef_129 p) := by
    ext i j; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [this, map_sum]
  simp [map_smul]

theorem aux_lem_3004 : auxDef_12675 := by
  intro h_step_45494 h_step_3579 h_step_10585 h_step_25364 g M hM2 aux_sym_7333
  obtain ⟨L, hL, h_step_42484⟩ := h_step_45494 g M hM2 aux_sym_7333
  refine ⟨L, hL, fun C hC aux_sym_7773 τ hτ => ?_⟩
  obtain ⟨hunit, h_step_16678, κ, hκ, hθ⟩ := h_step_42484 C hC aux_sym_7773 τ hτ
  refine ⟨hunit, h_step_16678, κ, hκ, hθ, fun f => ?_⟩
  have hCs : (C.map (Int.cast : ℤ → ℂ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.transpose_map, hC.eq]
  generalize h_step_10688 : C.map (Int.cast : ℤ → ℂ) = aux_sym_2428 at hCs hunit h_step_16678 hκ hθ ⊢
  have h_step_15243 : (aux_sym_2428 * τ + 1).det ≠ 0 := hunit.ne_zero
  have h_step_18868 : κ ≠ 0 := by
    rintro rfl; apply h_step_15243; rw [← hκ]; ring
  obtain ⟨c₀, hc₀⟩ := h_step_25364 g M hM2 aux_sym_7333 τ hτ
  have h_step_51854 := mem_of_matrix_complex_lem_2 hτ
  have h_step_22761 := mem_of_matrix_complex_lem_2 h_step_16678
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let P : Matrix (Fin g) (Fin g) ℂ := ((aux_sym_2428 * τ + 1)⁻¹)ᵀ
  let h_step_17604 := fun c => fderiv ℂ (matrixComplexDef_96 M c) (Matrix.of.symm (τ * (aux_sym_2428 * τ + 1)⁻¹))
  let h_step_13821 := fun c => fderiv ℂ (matrixComplexDef_96 M c) (Matrix.of.symm τ)
  have key : ∀ q : auxDef_8359 g, ∃ k : ℂ, ∀ c : aux_sym_10374 g M,
      h_step_17604 c (Matrix.of.symm (P * matrixComplexDef_129 q * Pᵀ)) =
        k * matrixComplexDef_138 M τ c + κ * h_step_13821 c (Matrix.of.symm (matrixComplexDef_129 q)) := by
    intro q
    have hψ : ∀ c : aux_sym_10374 g M, HasDerivAt (fun t : ℂ => matrixComplexDef_138 M
        ((τ + t • matrixComplexDef_129 q) * (aux_sym_2428 * (τ + t • matrixComplexDef_129 q) + 1)⁻¹) c)
        (h_step_17604 c (Matrix.of.symm (P * matrixComplexDef_129 q * Pᵀ))) 0 := by
      intro c
      have h := matrix_complex_of_det_lem_4 (E := matrixComplexDef_129 q) hτ.1 hCs rfl h_step_15243
      have hP : P * matrixComplexDef_129 q * Pᵀ =
          ((aux_sym_2428 * τ + 1)⁻¹)ᵀ * matrixComplexDef_129 q * (aux_sym_2428 * τ + 1)⁻¹ := by
        simp only [P, Matrix.transpose_transpose]
      rw [hP]
      exact (matrix_complex_lem h_step_3579 h_step_10585 c h_step_22761).hasFDerivAt.comp_hasDerivAt_of_eq 0
        h (by rw [zero_smul, add_zero]; rfl)
    have hl : ∀ c : aux_sym_10374 g M, HasDerivAt
        (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 q) c)
        (h_step_13821 c (Matrix.of.symm (matrixComplexDef_129 q))) 0 :=
      fun c => matrix_complex_lem_34 h_step_3579 h_step_10585 c h_step_51854 _
    have hden : matrixComplexDef_138 M (τ + (0 : ℂ) • matrixComplexDef_129 q) c₀ ≠ 0 := by simpa using hc₀
    have hr := (hψ c₀).div (hl c₀) hden
    refine ⟨(h_step_17604 c₀ (Matrix.of.symm (P * matrixComplexDef_129 q * Pᵀ)) *
        matrixComplexDef_138 M τ c₀ - matrixComplexDef_138 M (τ * (aux_sym_2428 * τ + 1)⁻¹) c₀ *
        h_step_13821 c₀ (Matrix.of.symm (matrixComplexDef_129 q))) / matrixComplexDef_138 M τ c₀ ^ 2, fun c => ?_⟩
    have aux_sym_398 : (fun t : ℂ => matrixComplexDef_138 M
        ((τ + t • matrixComplexDef_129 q) * (aux_sym_2428 * (τ + t • matrixComplexDef_129 q) + 1)⁻¹) c) =ᶠ[𝓝 0]
        fun t => matrixComplexDef_138 M
          ((τ + t • matrixComplexDef_129 q) * (aux_sym_2428 * (τ + t • matrixComplexDef_129 q) + 1)⁻¹) c₀ /
          matrixComplexDef_138 M (τ + t • matrixComplexDef_129 q) c₀ *
          matrixComplexDef_138 M (τ + t • matrixComplexDef_129 q) c := by
      filter_upwards [complex_eventually_of_matrix_lem_2 hτ (aux_lem_32004 q),
        (hl c₀).continuousAt.eventually_ne hden] with t hS aux_sym_8036
      obtain ⟨-, -, h_step_11781, -, h_step_21041⟩ := h_step_42484 C hC aux_sym_7773 _ hS
      rw [h_step_10688] at h_step_21041
      rw [h_step_21041 c, h_step_21041 c₀]
      field_simp
    have h2 := (hψ c).unique ((hr.mul (hl c)).congr_of_eventuallyEq aux_sym_398)
    rw [h2]
    simp only [Pi.div_apply, zero_smul, add_zero]
    rw [hθ c₀, mul_div_assoc, div_self hc₀, mul_one]
  choose k hk using key
  have aux_sym_10077 : ∀ (c : aux_sym_10374 g M) (q : auxDef_8359 g),
      ∑ p, matrixComplexDerivDef_16 M (τ * (aux_sym_2428 * τ + 1)⁻¹) c p * matrixComplexDef_100 P p q =
        matrixComplexDef_138 M τ c * (k q / (2 * Real.pi * I)) + matrixComplexDerivDef_16 M τ c q * κ := by
    intro c q
    have e1 := matrix_sum_of_complex_lem_2 (h_step_17604 c) (of_matrix_complex_lem_131 P (aux_lem_32004 q))
    have h := hk q c
    rw [e1] at h
    simp only [aux_lem_25661 h_step_3579 h_step_10585 c h_step_22761, aux_lem_25661 h_step_3579 h_step_10585 c h_step_51854,
      matrixComplexDef_100, Matrix.of_apply]
    have hs : ∑ p, fderiv ℂ (matrixComplexDef_96 M c) (Matrix.of.symm (τ * (aux_sym_2428 * τ + 1)⁻¹))
        (Matrix.of.symm (matrixComplexDef_129 p)) / (2 * Real.pi * I) *
          matrixComplexDef_194 p (P * matrixComplexDef_129 q * Pᵀ) =
        (∑ p, matrixComplexDef_194 p (P * matrixComplexDef_129 q * Pᵀ) *
          h_step_17604 c (Matrix.of.symm (matrixComplexDef_129 p))) / (2 * Real.pi * I) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by simp only [h_step_17604]; ring
    rw [hs, h]
    simp only [h_step_13821]
    ring
  let J : Matrix (Fin g) (Fin g) ℂ → Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ :=
    fun σ => Matrix.of fun s t => t.elim (matrixComplexDef_138 M σ (f s)) fun p =>
      matrixComplexDerivDef_16 M σ (f s) p
  have aux_sym_5952 : J (τ * (aux_sym_2428 * τ + 1)⁻¹) * matrixComplexOptionDef_9 1 (fun _ => 0) (matrixComplexDef_100 P) =
      J τ * matrixComplexOptionDef_9 κ (fun q => k q / (2 * Real.pi * I)) (diagonal fun _ => κ) := by
    ext s (_ | q)
    · simp [J, matrixComplexOptionDef_9, Matrix.mul_apply, Fintype.sum_option, hθ, mul_comm]
    · simp only [J, matrixComplexOptionDef_9, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply,
        Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.diagonal_apply]
      rw [aux_sym_10077 (f s) q]
      simp
  have aux_sym_6395 := congr_arg Matrix.det aux_sym_5952
  rw [det_mul, det_mul, det_eq_of_matrix_complex_lem_12, det_eq_of_matrix_complex_lem_12, det_eq_of_matrix_complex_lem_24, det_diagonal,
    Finset.prod_const, Finset.card_univ, card_eq_lem_173] at aux_sym_6395
  have hP : P.det = (aux_sym_2428 * τ + 1).det⁻¹ := by
    simp only [P, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hP, ← hκ, one_mul] at aux_sym_6395
  have hW : auxDef_8630 M (τ * (aux_sym_2428 * τ + 1)⁻¹) f =
      auxDef_8630 M τ f * (κ * κ ^ (g * (g + 1) / 2)) * (κ ^ 2) ^ (g + 1) := by
    have : auxDef_8630 M (τ * (aux_sym_2428 * τ + 1)⁻¹) f = (J (τ * (aux_sym_2428 * τ + 1)⁻¹)).det := rfl
    rw [this, show auxDef_8630 M τ f = (J τ).det from rfl]
    rw [← aux_sym_6395, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 h_step_18868), one_pow, mul_one]
  rw [hW, auxDef_4242]
  ring

end aux_sym_5167.aux_sym_6953
