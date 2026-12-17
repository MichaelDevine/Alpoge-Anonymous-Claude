module
public import Proofs.MvPolynomial.MvpolyMatrixIdeal18

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

private lemma eq_of_matrix_complex_lem_26 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma eq_of_matrix_complex_lem_202 (hA : matrixDetComplexDef_61) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, matrixComplexDef_22 β (matrixComplexDef_22 γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, eq_of_matrix_complex_lem_26]

private def matrixComplexDef_162 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : auxDef_8359 g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma sum_eq_of_matrix_complex_lem_10 {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : auxDef_8359 g, matrixComplexDef_162 A p • matrixComplexDef_129 p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [matrixComplexDef_162, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrixComplexDef_162]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [matrixComplexDef_162, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma eq_of_matrix_complex_lem_233 {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : matrixComplexSumDef_16 τ (matrixComplexDef_162 (A - τ)) = A := by
  rw [matrixComplexSumDef_16, sum_eq_of_matrix_complex_lem_10 (hA.sub hτ), add_sub_cancel]

private lemma tendsto_nhds_of_matrix_lem_10 {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (matrixComplexSumDef_16 τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => matrixComplexDef_162 (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold matrixComplexDef_162
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : matrixComplexDef_162 (τ - τ) = 0 := by
    funext p
    simp [matrixComplexDef_162]
  have ht : Tendsto (fun n => matrixComplexDef_162 (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : matrixComplexSumDef_16 τ 0 = τ := by simp [matrixComplexSumDef_16]
  simp only [Function.comp_def, eq_of_matrix_complex_lem_233 hτ (hu _), hc0] at hat
  exact hat

private lemma norm_le_of_matrix_complex_lem_4 {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : matrixComplexSumDef_13 c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have aux_sym_6739 : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) aux_sym_6739)

private lemma of_matrix_complex_lem_28 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (h_step_23599 : ∀ n, matrixComplexSumDef_13 c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : AuxNs1421 τ := by
  have h_step_1308 : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((h_step_1308 j i).congr fun n => (hsymm n).apply i j) (h_step_1308 i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h_step_1308 i i))
      (Eventually.of_forall fun n => (h_step_23599 n).1 i)
  have aux_sym_4336 : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (h_step_23599 n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := aux_sym_4336 x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma log_le_of_exp_lem_21 {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have aux_sym_4200 := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have aux_sym_5417 := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' aux_sym_4200.ne', Real.log_exp] at aux_sym_5417
  rw [le_div_iff₀ hδ]
  linarith

private lemma complex_eq_lem_210 {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma mem_of_matrix_complex_lem_4 (hA : matrixDetComplexDef_61) (aux_sym_5952 : matrixDetComplexDef_53)
    (hθ : matrixComplexDistDef_4) (hW : matrixComplexDistDef_3) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, matrixComplexSumDef_13 c (matrixComplexDef_22 γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : aux_sym_10374 g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (matrixComplexDef_120 g M))
    {T : Finset (aux_sym_10374 g M)} (hT : finsetDef_323 M T)
    (hχ : eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) : x ∈ matrixComplexDef_120 g M := by
  classical
  obtain ⟨u, h_step_28086, h_step_49148⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using h_step_28086
  choose γ hγ h_step_23599 using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => matrixComplexDef_22 (γ k) (τ k)
  have h_step_1765 : ∀ k, AuxNs1421 (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ h_step_37521 using fun k => eq_of_matrix_complex_lem_202 hA (hγ k) (hτ k)
  choose σ ζ hζ h_step_52940 aux_sym_3024 using fun k => aux_sym_5952 g M h2 hM (β k) (hβ k)
  choose h h_step_269 h_step_17020 h_step_10539 using fun k => aux_sym_3024 k (τ' k) (h_step_1765 k)
  have h_step_22660 : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * matrixComplexDef_138 M (τ' k) (σ k c) := by
    intro k c
    have e := h_step_17020 k c
    rw [h_step_37521 k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have h_step_14749 : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ auxDef_4242 g * (∏ s, ζ k (f s)) *
      auxDef_8630 M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := h_step_10539 k f
    rw [h_step_37521 k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have h_step_20110 : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u h_step_49148)
  have h_step_23733 : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h_step_23733 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (h_step_1765 k) (h_step_23599 k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (h_step_23733 k)
    rw [h_step_22660, Equiv.apply_symm_apply, norm_mul, norm_mul, h_step_20110, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_step_23026 : ∀ (S : Finset (aux_sym_10374 g M)) (y : aux_sym_10374 g M → ℂ),
      eval y (mvpolyComplexFinsetDef_19 S) = ∏ c ∈ S, y c := by
    intro S y
    simp [mvpolyComplexFinsetDef_19, map_prod]
  have h_step_51934 : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp h_step_49148
  have h_step_30991 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [h_step_23026] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have aux_sym_398 : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp h_step_51934).eventually (lt_mem_nhds (half_lt_self h_step_30991))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have aux_sym_6778 : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply log_le_of_exp_lem_21 (half_pos h_step_30991) hδ
    have aux_sym_8200 : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (aux_sym_5297 M (τ' k)) (mvpolyComplexFinsetDef_19 (T.map (σ k).toEmbedding)) := by
      rw [h_step_23026, Finset.prod_map]
      simp only [h_step_22660, Finset.prod_mul_distrib, Finset.prod_const, aux_sym_5297,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => h_step_20110 k c
    have h_step_31253 := (hCD (τ' k) (h_step_1765 k) (h_step_23599 k)).2.2 _ (h_step_52940 k T hT)
    rw [aux_sym_8200, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) h_step_31253 (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (aux_sym_10374 g M ≃ aux_sym_10374 g M)) ×ˢ
      Set.pi Set.univ (fun _ : aux_sym_10374 g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => complex_eq_lem_210 hN)
  have h_step_25427 : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (aux_sym_10374 g M ≃ aux_sym_10374 g M)) ×ˢ
      Set.pi Set.univ (fun _ : aux_sym_10374 g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, h_step_10285⟩, -, hi⟩ := hIfin.frequently_exists.1 h_step_25427
  obtain ⟨φ, hφ, h_step_36838⟩ := extraction_of_frequently_atTop (hi.and_eventually aux_sym_398)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have h_step_12561 : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (norm_le_of_matrix_complex_lem_4 hc0 (h_step_23599 _) (aux_sym_6778 _ (h_step_36838 n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨h_step_32496, h_step_54629⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall h_step_12561
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have h_step_43450 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (h_step_32496 : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 h_step_32496) := (continuous_fst.tendsto _).comp hlim
    have h_step_55675 : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [h_step_55675]
    exact e
  have h_step_22778 : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 h_step_54629) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 h_step_54629) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have h_step_10628 : AuxNs1421 (h_step_32496 : Matrix (Fin g) (Fin g) ℂ) :=
    of_matrix_complex_lem_28 hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (h_step_1765 _).1)
      (fun n => h_step_23599 _) h_step_43450
  obtain ⟨ε₁, hε₁, -, h_step_5732⟩ := hθ g M h_step_32496 h_step_10628
  obtain ⟨ε₂, hε₂, -, h_step_16388⟩ := hW g M h_step_32496 h_step_10628
  have h_step_604 : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (h_step_36838 (φ₂ n)).1).1
  have h_step_26953 : ∀ n, ζ (φ (φ₂ n)) = h_step_10285 := fun n => (Prod.ext_iff.1 (h_step_36838 (φ₂ n)).1).2
  have h_step_54499 : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := h_step_49148.comp hψ.tendsto_atTop
  have h_step_15263 : ∀ c, x (Sum.inl c) = h_step_54629 * h_step_10285 c * matrixComplexDef_138 M h_step_32496 (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp h_step_54499
    have h_step_32036 := tendsto_nhds_of_matrix_lem_10 (F := fun τ => matrixComplexDef_138 M τ (σ₀ c)) h_step_10628.1 hε₁
      (h_step_5732 (σ₀ c)).continuousOn (fun n => (h_step_1765 _).1) h_step_43450
    have h2 := (h_step_22778.mul_const (h_step_10285 c)).mul h_step_32036
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_step_22660, h_step_604, h_step_26953]
  have hxW : ∀ f, x (Sum.inr f) = h_step_54629 ^ auxDef_4242 g * (∏ s, h_step_10285 (f s)) *
      auxDef_8630 M h_step_32496 (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp h_step_54499
    have hWl := tendsto_nhds_of_matrix_lem_10 (F := fun τ => auxDef_8630 M τ (fun s => σ₀ (f s))) h_step_10628.1
      hε₂ (h_step_16388 (fun s => σ₀ (f s))).continuousOn (fun n => (h_step_1765 _).1) h_step_43450
    have h2 := ((h_step_22778.pow (auxDef_4242 g)).mul_const (∏ s, h_step_10285 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_step_14749, h_step_604, h_step_26953]
  obtain ⟨h₀, h_step_25312, h_step_17626, h_step_41050⟩ := aux_sym_3024 (φ (φ₂ 0)) h_step_32496 h_step_10628
  rw [h_step_604, h_step_26953] at h_step_17626 h_step_41050
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) h_step_32496 h_step_10628
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h_step_25312
    exact hact.1.ne_zero h_step_25312.symm
  refine ⟨matrixComplexDef_22 (β (φ (φ₂ 0))) h_step_32496, hact.2.1, h_step_54629 / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, h_step_15263 c, h_step_17626 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, h_step_41050 f, div_pow]
    field_simp

theorem aux_lem_23464 : auxDef_11209 := by
  intro hA hR aux_sym_5952 hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM aux_sym_2075 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM aux_sym_2075
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact mem_of_matrix_complex_lem_4 hA aux_sym_5952 hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ aux_sym_2075) hM hc0 hc hδ hCD hx
    hT hχ

end aux_sym_5167.aux_sym_6953
