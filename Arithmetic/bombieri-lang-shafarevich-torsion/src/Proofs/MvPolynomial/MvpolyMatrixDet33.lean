module
public import Proofs.Matrix.MatrixComplexNhds

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Filter Topology

variable {g : ℕ}

private def auxDef_942 (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : auxDef_8359 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma continuous_of_matrix_complex_lem_2 (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (auxDef_942 τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [auxDef_942, h, ↓reduceIte]
    fun_prop
  · simp only [auxDef_942, h, ↓reduceIte]
    fun_prop

private lemma eq_zero_of_matrix_complex_lem_7 (τ₀ : Matrix (Fin g) (Fin g) ℂ) : auxDef_942 τ₀ τ₀ = 0 := by
  funext p
  simp [auxDef_942]

private lemma eq_of_matrix_complex_lem_288 {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : matrixComplexSumDef_16 τ₀ (auxDef_942 τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with h_step_7547
  suffices hs : ∑ p, auxDef_942 τ₀ τ p • matrixComplexDef_129 p = D by
    rw [matrixComplexSumDef_16, hs, h_step_7547, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [auxDef_942, hij.ne, hij.ne', h_step_7547]
    · rintro ⟨⟨a, b⟩, hab⟩ - aux_sym_8036
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) aux_sym_8036
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [auxDef_942, h_step_7547]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - aux_sym_8036
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) aux_sym_8036
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [auxDef_942, hij.ne, hij.ne', h_step_7547]
      simpa [h_step_7547, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - aux_sym_8036
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) aux_sym_8036
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma complex_deriv_eq_of_norm_lem {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma matrix_complex_of_option_lem (hsmooth : matrixComplexDistDef_5) (g M : ℕ)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDetComplexDef_71 M p.1 p.2 I)
      {p | AuxNs1421 p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : AuxNs1421 τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with h_step_6651
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (auxDef_8359 g → ℂ) × (Fin g → ℂ) :=
    fun q => (auxDef_942 τ₀ q.1, q.2) with h_step_8332
  have hΦ : Continuous Φ := (continuous_of_matrix_complex_lem_2 τ₀).comp continuous_fst |>.prodMk continuous_snd
  have h_step_53276 : Φ (τ₀, z₀) ∈ U := by
    simp [h_step_8332, h_step_6651, eq_zero_of_matrix_complex_lem_7, hε]
  have h_step_38432 : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds h_step_53276
  set F : aux_sym_10374 g M → (auxDef_8359 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => aux_sym_3667 M (matrixComplexSumDef_16 τ₀ p.1) p.2 c with h_step_29193
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (auxDef_8359 g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with h_step_15761
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (auxDef_8359 g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt h_step_38432).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt h_step_38432).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | AuxNs1421 p.1}] (τ₀, z₀),
      matrixDetComplexDef_71 M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds h_step_38432)] with q hq h_step_51167
    obtain ⟨τ, z⟩ := q
    have hτ : AuxNs1421 τ := hq
    have h_step_206 : matrixComplexSumDef_16 τ₀ (auxDef_942 τ₀ τ) = τ := eq_of_matrix_complex_lem_288 h₀.1 hτ.1
    simp only [h_step_15761, matrixDetComplexDef_71]
    congr 1
    ext s t
    cases t with
    | none => simp [h_step_29193, h_step_8332, h_step_206]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds h_step_51167)
      have := complex_deriv_eq_of_norm_lem hd
      simp only [Matrix.of_apply, Option.elim_some, h_step_8332]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [h_step_29193, h_step_206]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def matrixComplexOptionDef_15 (M : ℕ) (I : Option (Fin g) → aux_sym_10374 g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (matrixDetComplexDef_71 M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma eq_of_matrix_complex_lem_103 {M : ℕ} (I : Option (Fin g) → aux_sym_10374 g M)
    (aux_sym_4750 : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), AuxNs1421 τ₁ → AuxNs1421 τ₂ →
      aux_sym_534 M τ₁ z₁ s₁ t₁ = aux_sym_534 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDetComplexDef_71 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDetComplexDef_71 M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : AuxNs1421 p.1) :
    matrixComplexOptionDef_8 M I (aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2) = matrixComplexOptionDef_15 M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      AuxNs1421 p'.1 ∧ aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        aux_sym_534 M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [matrixComplexOptionDef_8, dite_eq_left_of_eq_true (eq_true h), matrixComplexOptionDef_15, ← mul_div_assoc,
    ← mul_div_assoc, aux_sym_4750 _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma matrix_complex_of_option_lem_2 (hsmooth : matrixComplexDistDef_5) {M : ℕ}
    (I : Option (Fin g) → aux_sym_10374 g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixComplexOptionDef_15 M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | AuxNs1421 (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | AuxNs1421 (Matrix.of w.1)} {p | AuxNs1421 p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixDetComplexDef_71 M (Matrix.of w.1) w.2.1 I) {w | AuxNs1421 (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDetComplexDef_71 M p.1 p.2 I)
      (matrix_complex_of_option_lem hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold matrixComplexOptionDef_15
  exact h2.continuousOn.mul (h1.div_const _)

private def aux_decl_337 {M : ℕ} (a c : ℂ) (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma continuous_of_complex_lem_33 {M : ℕ} (a c : ℂ) :
    Continuous (aux_decl_337 (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [aux_decl_337, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [aux_decl_337, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma eq_of_matrix_complex_lem_236 {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    aux_decl_337 a c (aux_sym_534 M τ z s t) = aux_sym_534 M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [aux_decl_337, aux_sym_534, mul_assoc]

private lemma eq_of_matrix_complex_lem_96 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    aux_sym_534 M τ z 1 1 = matrixComplexDef_45 M τ z := by
  funext k
  cases k <;> simp [aux_sym_534, matrixComplexDef_45, aux_sym_5297]

private lemma ne_zero_of_complex_lem_83 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
      MvPolynomial.eval (fun c => aux_sym_534 M τ z s r (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, aux_sym_8036⟩ := h
  have aux_sym_6647 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn aux_sym_6647
  apply aux_sym_8036
  simp only [mvpolyComplexFinsetDef_19, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [aux_sym_534])

public theorem aux_lem_32348 (aux_sym_4750 : matrixComplexOptionDef_14)
    (hsmooth : matrixComplexDistDef_5) (himage : complexFinsetEvalDef)
    (h_step_42453 : matrixComplexNhdsDef_3) : continuousOptionDef := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := aux_sym_4750 g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, h_step_10582, h₃⟩ := h_step_42453 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have h_step_25663 := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have h_step_5912 := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have h_step_46332 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, h_step_54247⟩ := h_step_5912 x hx.1 hx.2.1 hx.2.2
  have hx' : x = aux_sym_534 M τ z s r := h_step_54247
  have hs : s ≠ 0 := ne_zero_of_complex_lem_83 (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [aux_sym_534, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, aux_sym_3667 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, h_step_5348⟩ := Metric.continuousWithinAt_iff.1
    (matrix_complex_of_option_lem_2 hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with h_step_14735
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have h_step_11817 : ‖s‖ * ε < δ := by
    rw [h_step_14735, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [h_step_14735, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, h_step_7839⟩ := h_step_46332 τ z hτ hθ ε hε
  have h_step_33415 : aux_decl_337 s⁻¹ r⁻¹ x = matrixComplexDef_45 M τ z := by
    rw [hx', eq_of_matrix_complex_lem_236, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, eq_of_matrix_complex_lem_96]
  have hpre : aux_decl_337 s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (continuous_of_complex_lem_33 s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [h_step_33415])
  obtain ⟨δ', aux_sym_5513, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', aux_sym_5513, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, h_step_42552⟩ := h_step_5912 y hy.1 hy.2.1 hy.2.2
  have hy' : y = aux_sym_534 M τ' z' s₁ r₁ := h_step_42552
  have h_step_33697 : aux_decl_337 s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', eq_of_matrix_complex_lem_236] at h_step_33697
  obtain ⟨τ'', h_step_48239, s', r', h_step_45830, heq, h_step_13612, aux_sym_1439, aux_sym_9897, hrc⟩ := h_step_7839 τ' z' _ _ hτ' h_step_33697
  have h_step_23510 : y = aux_sym_534 M τ'' h_step_48239 (s * s') (r * r') := by
    rw [← eq_of_matrix_complex_lem_236, heq, eq_of_matrix_complex_lem_236, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [h_step_23510, hx', eq_of_matrix_complex_lem_103 I h_step_25663 (τ'', h_step_48239, s * s', r * r') h_step_45830,
    eq_of_matrix_complex_lem_103 I h_step_25663 (τ, z, s, r) hτ]
  refine h_step_5348 (x := (fun i j => τ'' i j, h_step_48239, s * s', r * r')) h_step_45830 ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (h_step_13612 i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (aux_sym_1439 j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left aux_sym_9897.le (norm_nonneg s)).trans_lt h_step_11817
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end aux_sym_5167.aux_sym_6953
