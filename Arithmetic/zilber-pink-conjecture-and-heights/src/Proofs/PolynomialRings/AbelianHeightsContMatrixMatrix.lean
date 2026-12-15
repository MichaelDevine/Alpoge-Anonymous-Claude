module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred54

noncomputable section

namespace Arithmetic2.AbelianHeights

open Filter Topology

variable {g : ℕ}

private def contMatrixMatrixDef (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : matrixDef_580 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma cont_prop_of_matrix_lem (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (contMatrixMatrixDef τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [contMatrixMatrixDef, h, ↓reduceIte]
    fun_prop
  · simp only [contMatrixMatrixDef, h, ↓reduceIte]
    fun_prop

private lemma matrix_eq_zero_lem_94 (τ₀ : Matrix (Fin g) (Fin g) ℂ) : contMatrixMatrixDef τ₀ τ₀ = 0 := by
  funext p
  simp [contMatrixMatrixDef]

private lemma polynomial_rings_eq_of_matrix_lem_184 {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : matrixSumMatrixDef_22 τ₀ (contMatrixMatrixDef τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with h_step_hyp_8568
  suffices hs : ∑ p, contMatrixMatrixDef τ₀ τ p • matrixDef_632 p = D by
    rw [matrixSumMatrixDef_22, hs, h_step_hyp_8568, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixDef_632, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [contMatrixMatrixDef, hij.ne, hij.ne', h_step_hyp_8568]
    · rintro ⟨⟨a, b⟩, hab⟩ - coeff_ne_zero_of_val_lem
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) coeff_ne_zero_of_val_lem
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [contMatrixMatrixDef, h_step_hyp_8568]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - coeff_ne_zero_of_val_lem
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) coeff_ne_zero_of_val_lem
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [contMatrixMatrixDef, hij.ne, hij.ne', h_step_hyp_8568]
      simpa [h_step_hyp_8568, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - coeff_ne_zero_of_val_lem
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) coeff_ne_zero_of_val_lem
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma cont_deriv_eq_of_diff_lem {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma cont_matrix_abs_eq_lem (hsmooth : IsMatrixNormExistsPred8) (g M : ℕ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_878 M p.1 p.2 I)
      {p | Siegel p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : Siegel τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with h_step_hyp_7584
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (matrixDef_580 g → ℂ) × (Fin g → ℂ) :=
    fun q => (contMatrixMatrixDef τ₀ q.1, q.2) with h_step_hyp_9482
  have hΦ : Continuous Φ := (cont_prop_of_matrix_lem τ₀).comp continuous_fst |>.prodMk continuous_snd
  have h_step_hyp_60184 : Φ (τ₀, z₀) ∈ U := by
    simp [h_step_hyp_9482, h_step_hyp_7584, matrix_eq_zero_lem_94, hε]
  have h_mem_hyp_2966 : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds h_step_hyp_60184
  set F : CoreArithmeticNs3768 g M → (matrixDef_580 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => matrixDef_362 M (matrixSumMatrixDef_22 τ₀ p.1) p.2 c with h_step_hyp_33128
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (matrixDef_580 g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with h_step_hyp_17858
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (matrixDef_580 g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt h_mem_hyp_2966).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt h_mem_hyp_2966).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel p.1}] (τ₀, z₀),
      matrixDef_878 M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds h_mem_hyp_2966)] with q hq h_mem_hyp_3974
    obtain ⟨τ, z⟩ := q
    have hτ : Siegel τ := hq
    have h_step_hyp_260 : matrixSumMatrixDef_22 τ₀ (contMatrixMatrixDef τ₀ τ) = τ := polynomial_rings_eq_of_matrix_lem_184 h₀.1 hτ.1
    simp only [h_step_hyp_17858, matrixDef_878]
    congr 1
    ext s t
    cases t with
    | none => simp [h_step_hyp_33128, h_step_hyp_9482, h_step_hyp_260]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds h_mem_hyp_3974)
      have := cont_deriv_eq_of_diff_lem hd
      simp only [Matrix.of_apply, Option.elim_some, h_step_hyp_9482]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [h_step_hyp_33128, h_step_hyp_260]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def matrixDef_844 (M : ℕ) (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (matrixDef_878 M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma polynomial_rings_prop_of_matrix_lem_22 {M : ℕ} (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (artin_galois_eq_lem_4258 : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      matrixDef_34 M τ₁ z₁ s₁ t₁ = matrixDef_34 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDef_878 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDef_878 M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : Siegel p.1) :
    polynomialRingsDef_498 M I (matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2) = matrixDef_844 M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p'.1 ∧ matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        matrixDef_34 M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [polynomialRingsDef_498, dite_eq_left_of_eq_true (eq_true h), matrixDef_844, ← mul_div_assoc,
    ← mul_div_assoc, artin_galois_eq_lem_4258 _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma cont_matrix_abs_eq_lem_2 (hsmooth : IsMatrixNormExistsPred8) {M : ℕ}
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixDef_844 M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | Siegel (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | Siegel (Matrix.of w.1)} {p | Siegel p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixDef_878 M (Matrix.of w.1) w.2.1 I) {w | Siegel (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_878 M p.1 p.2 I)
      (cont_matrix_abs_eq_lem hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold matrixDef_844
  exact h2.continuousOn.mul (h1.div_const _)

private def mvpolyPolyDegDef {M : ℕ} (a c : ℂ) (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma cont_prop_lem_72 {M : ℕ} (a c : ℂ) :
    Continuous (mvpolyPolyDegDef (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [mvpolyPolyDegDef, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [mvpolyPolyDegDef, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma polynomial_rings_eq_of_matrix_lem_142 {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    mvpolyPolyDegDef a c (matrixDef_34 M τ z s t) = matrixDef_34 M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [mvpolyPolyDegDef, matrixDef_34, mul_assoc]

private lemma polynomial_rings_eq_of_matrix_lem_58 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    matrixDef_34 M τ z 1 1 = matrixDef_232 M τ z := by
  funext k
  cases k <;> simp [matrixDef_34, matrixDef_232, matrixDef_484]

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
      MvPolynomial.eval (fun c => matrixDef_34 M τ z s r (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, coeff_ne_zero_of_val_lem⟩ := h
  have witt_subspace_eq_zero_lem_174 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn witt_subspace_eq_zero_lem_174
  apply coeff_ne_zero_of_val_lem
  simp only [mvpolyPolyProdDef_52, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [matrixDef_34])

public theorem polynomial_rings_prop_lem_1964 (artin_galois_eq_lem_4258 : IsMatrixExistsPred234)
    (hsmooth : IsMatrixNormExistsPred8) (himage : IsPolynomialRingsExistsPred38)
    (h_step_hyp_47996 : IsMatrixExistsPred54) : IsContExistsPred18 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := artin_galois_eq_lem_4258 g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, h_eq_hyp_1848, h₃⟩ := h_step_hyp_47996 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have h_eq_hyp_4470 := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have h_eq_hyp_1010 := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have h_eq_hyp_8066 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, h_step_hyp_61310⟩ := h_eq_hyp_1010 x hx.1 hx.2.1 hx.2.2
  have hx' : x = matrixDef_34 M τ z s r := h_step_hyp_61310
  have hs : s ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_112 (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [matrixDef_34, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, matrixDef_362 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, h_step_hyp_6126⟩ := Metric.continuousWithinAt_iff.1
    (cont_matrix_abs_eq_lem_2 hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with h_step_hyp_16728
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have h_norm_lt_hyp_12 : ‖s‖ * ε < δ := by
    rw [h_step_hyp_16728, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [h_step_hyp_16728, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, h_eq_hyp_1350⟩ := h_eq_hyp_8066 τ z hτ hθ ε hε
  have h_step_hyp_37832 : mvpolyPolyDegDef s⁻¹ r⁻¹ x = matrixDef_232 M τ z := by
    rw [hx', polynomial_rings_eq_of_matrix_lem_142, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, polynomial_rings_eq_of_matrix_lem_58]
  have hpre : mvpolyPolyDegDef s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (cont_prop_lem_72 s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [h_step_hyp_37832])
  obtain ⟨δ', prop_fld_1140, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', prop_fld_1140, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, h_step_hyp_48096⟩ := h_eq_hyp_1010 y hy.1 hy.2.1 hy.2.2
  have hy' : y = matrixDef_34 M τ' z' s₁ r₁ := h_step_hyp_48096
  have h_mem_hyp_2612 : mvpolyPolyDegDef s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', polynomial_rings_eq_of_matrix_lem_142] at h_mem_hyp_2612
  obtain ⟨τ'', h_step_hyp_54474, s', r', h_step_hyp_51768, heq, h_eq_hyp_2388, deriv_card_coeff_prop_lem, mvpoly_poly_supp_mem_lem_114, hrc⟩ := h_eq_hyp_1350 τ' z' _ _ hτ' h_mem_hyp_2612
  have h_step_hyp_26576 : y = matrixDef_34 M τ'' h_step_hyp_54474 (s * s') (r * r') := by
    rw [← polynomial_rings_eq_of_matrix_lem_142, heq, polynomial_rings_eq_of_matrix_lem_142, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [h_step_hyp_26576, hx', polynomial_rings_prop_of_matrix_lem_22 I h_eq_hyp_4470 (τ'', h_step_hyp_54474, s * s', r * r') h_step_hyp_51768,
    polynomial_rings_prop_of_matrix_lem_22 I h_eq_hyp_4470 (τ, z, s, r) hτ]
  refine h_step_hyp_6126 (x := (fun i j => τ'' i j, h_step_hyp_54474, s * s', r * r')) h_step_hyp_51768 ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (h_eq_hyp_2388 i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (deriv_card_coeff_prop_lem j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114.le (norm_nonneg s)).trans_lt h_norm_lt_hyp_12
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end Arithmetic2.AbelianHeights
