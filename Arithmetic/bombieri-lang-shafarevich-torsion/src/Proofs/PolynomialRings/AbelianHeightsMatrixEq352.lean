module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

private lemma matrix_eq_lem_352 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma polynomial_rings_exists_of_matrix_lem_8 (hA : IsMatrixDetMemPred8) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, matrixMatrixDef_50 β (matrixMatrixDef_50 γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, matrix_eq_lem_352]

private def matrixSumMatrixDef_24 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : matrixDef_580 g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma polynomial_rings_eq_of_matrix_sum_lem {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : matrixDef_580 g, matrixSumMatrixDef_24 A p • matrixDef_632 p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixDef_632, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [matrixSumMatrixDef_24, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrixSumMatrixDef_24]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [matrixSumMatrixDef_24, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma polynomial_rings_eq_of_matrix_lem_140 {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : matrixSumMatrixDef_22 τ (matrixSumMatrixDef_24 (A - τ)) = A := by
  rw [matrixSumMatrixDef_22, polynomial_rings_eq_of_matrix_sum_lem (hA.sub hτ), add_sub_cancel]

private lemma tendsto_eq_of_cont_matrix_lem {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (matrixSumMatrixDef_22 τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => matrixSumMatrixDef_24 (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold matrixSumMatrixDef_24
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : matrixSumMatrixDef_24 (τ - τ) = 0 := by
    funext p
    simp [matrixSumMatrixDef_24]
  have ht : Tendsto (fun n => matrixSumMatrixDef_24 (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : matrixSumMatrixDef_22 τ 0 = τ := by simp [matrixSumMatrixDef_22]
  simp only [Function.comp_def, polynomial_rings_eq_of_matrix_lem_140 hτ (hu _), hc0] at hat
  exact hat

private lemma norm_abs_le_of_matrix_sum_lem {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsMatrixAbsSumLePred c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have core_arithmetic_eq_of_has_deriv_lem : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) core_arithmetic_eq_of_has_deriv_lem)

private lemma matrix_linear_prop_of_matrix_tendsto_lem {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (h_step_hyp_26672 : ∀ n, IsMatrixAbsSumLePred c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : Siegel τ := by
  have h_step_hyp_1538 : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((h_step_hyp_1538 j i).congr fun n => (hsymm n).apply i j) (h_step_hyp_1538 i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (h_step_hyp_1538 i i))
      (Eventually.of_forall fun n => (h_step_hyp_26672 n).1 i)
  have sumDef_264 : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (h_step_hyp_26672 n).2.2.1 m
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
    have := sumDef_264 x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma log_le_of_exp_lem_32 {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have matrix_linear_eq_lem_5150 := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have diff_on_diff_exists_lem_8 := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' matrix_linear_eq_lem_5150.ne', Real.log_exp] at diff_on_diff_exists_lem_8
  rw [le_div_iff₀ hδ]
  linarith

private lemma poly_matrix_abs_exists_lem {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma polynomial_rings_prop_of_matrix_norm_lem (hA : IsMatrixDetMemPred8) (matrix_eq_zero_lem_168 : IsMatrixDetExistsPred46)
    (hθ : IsMatrixNormExistsPred6) (hW : IsMatrixNormExistsPred4) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsMatrixAbsSumLePred c (matrixMatrixDef_50 γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (IsMvpolyPolyIdealExistsPred112 g M))
    {T : Finset (CoreArithmeticNs3768 g M)} (hT : IsMvpolyPolyAbsLtPred M T)
    (hχ : eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) : x ∈ IsMvpolyPolyIdealExistsPred112 g M := by
  classical
  obtain ⟨u, h_submodule_mem_hyp_40, h_step_hyp_55510⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using h_submodule_mem_hyp_40
  choose γ hγ h_step_hyp_26672 using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => matrixMatrixDef_50 (γ k) (τ k)
  have h_step_hyp_2044 : ∀ k, Siegel (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ h_mem_hyp_2884 using fun k => polynomial_rings_exists_of_matrix_lem_8 hA (hγ k) (hτ k)
  choose σ ζ hζ h_step_hyp_59844 absDef_164 using fun k => matrix_eq_zero_lem_168 g M h2 hM (β k) (hβ k)
  choose h h_log_height_hyp h_le_hyp_4692 h_log_height_hyp_20 using fun k => absDef_164 k (τ' k) (h_step_hyp_2044 k)
  have h_step_hyp_25638 : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * matrixDef_668 M (τ' k) (σ k c) := by
    intro k c
    have e := h_le_hyp_4692 k c
    rw [h_mem_hyp_2884 k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have h_step_hyp_16744 : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ abelianHeightsDef_282 g * (∏ s, ζ k (f s)) *
      matrixDetMatrixDef_8 M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := h_log_height_hyp_20 k f
    rw [h_mem_hyp_2884 k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have h_norm_hyp_56 : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u h_step_hyp_55510)
  have h_sum_hyp_130 : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h_sum_hyp_130 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (h_step_hyp_2044 k) (h_step_hyp_26672 k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (h_sum_hyp_130 k)
    rw [h_step_hyp_25638, Equiv.apply_symm_apply, norm_mul, norm_mul, h_norm_hyp_56, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_step_hyp_26042 : ∀ (S : Finset (CoreArithmeticNs3768 g M)) (y : CoreArithmeticNs3768 g M → ℂ),
      eval y (mvpolyPolyProdDef_52 S) = ∏ c ∈ S, y c := by
    intro S y
    simp [mvpolyPolyProdDef_52, map_prod]
  have h_tendsto_hyp_136 : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp h_step_hyp_55510
  have h_le_hyp_8654 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [h_step_hyp_26042] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp h_tendsto_hyp_136).eventually (lt_mem_nhds (half_lt_self h_le_hyp_8654))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have matrix_linear_mem_lem_1702 : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply log_le_of_exp_lem_32 (half_pos h_le_hyp_8654) hδ
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (matrixDef_484 M (τ' k)) (mvpolyPolyProdDef_52 (T.map (σ k).toEmbedding)) := by
      rw [h_step_hyp_26042, Finset.prod_map]
      simp only [h_step_hyp_25638, Finset.prod_mul_distrib, Finset.prod_const, matrixDef_484,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => h_norm_hyp_56 k c
    have h_exists_hyp_268 := (hCD (τ' k) (h_step_hyp_2044 k) (h_step_hyp_26672 k)).2.2 _ (h_step_hyp_59844 k T hT)
    rw [mvpoly_poly_tot_deg_le_lem_206, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) h_exists_hyp_268 (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)) ×ˢ
      Set.pi Set.univ (fun _ : CoreArithmeticNs3768 g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => poly_matrix_abs_exists_lem hN)
  have h_frequently_hyp : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)) ×ˢ
      Set.pi Set.univ (fun _ : CoreArithmeticNs3768 g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, h_step_hyp_11688⟩, -, hi⟩ := hIfin.frequently_exists.1 h_frequently_hyp
  obtain ⟨φ, hφ, h_step_hyp_41756⟩ := extraction_of_frequently_atTop (hi.and_eventually matrix_linear_eq_of_mvpoly_poly_lem_12)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have h_mem_hyp_1020 : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (norm_abs_le_of_matrix_sum_lem hc0 (h_step_hyp_26672 _) (matrix_linear_mem_lem_1702 _ (h_step_hyp_41756 n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨h_step_hyp_36816, h_step_hyp_61730⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall h_mem_hyp_1020
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have h_tendsto_hyp_120 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (h_step_hyp_36816 : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 h_step_hyp_36816) := (continuous_fst.tendsto _).comp hlim
    have h_eq_hyp_9734 : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [h_eq_hyp_9734]
    exact e
  have h_tendsto_hyp_54 : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 h_step_hyp_61730) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 h_step_hyp_61730) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have h_step_hyp_12064 : Siegel (h_step_hyp_36816 : Matrix (Fin g) (Fin g) ℂ) :=
    matrix_linear_prop_of_matrix_tendsto_lem hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (h_step_hyp_2044 _).1)
      (fun n => h_step_hyp_26672 _) h_tendsto_hyp_120
  obtain ⟨ε₁, hε₁, -, h_cont_hyp_32⟩ := hθ g M h_step_hyp_36816 h_step_hyp_12064
  obtain ⟨ε₂, hε₂, -, h_cont_hyp_88⟩ := hW g M h_step_hyp_36816 h_step_hyp_12064
  have h_step_hyp_732 : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (h_step_hyp_41756 (φ₂ n)).1).1
  have h_step_hyp_30540 : ∀ n, ζ (φ (φ₂ n)) = h_step_hyp_11688 := fun n => (Prod.ext_iff.1 (h_step_hyp_41756 (φ₂ n)).1).2
  have h_tendsto_hyp_148 : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := h_step_hyp_55510.comp hψ.tendsto_atTop
  have h_step_hyp_17298 : ∀ c, x (Sum.inl c) = h_step_hyp_61730 * h_step_hyp_11688 c * matrixDef_668 M h_step_hyp_36816 (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp h_tendsto_hyp_148
    have h_eq_hyp_5564 := tendsto_eq_of_cont_matrix_lem (F := fun τ => matrixDef_668 M τ (σ₀ c)) h_step_hyp_12064.1 hε₁
      (h_cont_hyp_32 (σ₀ c)).continuousOn (fun n => (h_step_hyp_2044 _).1) h_tendsto_hyp_120
    have h2 := (h_tendsto_hyp_54.mul_const (h_step_hyp_11688 c)).mul h_eq_hyp_5564
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_step_hyp_25638, h_step_hyp_732, h_step_hyp_30540]
  have hxW : ∀ f, x (Sum.inr f) = h_step_hyp_61730 ^ abelianHeightsDef_282 g * (∏ s, h_step_hyp_11688 (f s)) *
      matrixDetMatrixDef_8 M h_step_hyp_36816 (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp h_tendsto_hyp_148
    have hWl := tendsto_eq_of_cont_matrix_lem (F := fun τ => matrixDetMatrixDef_8 M τ (fun s => σ₀ (f s))) h_step_hyp_12064.1
      hε₂ (h_cont_hyp_88 (fun s => σ₀ (f s))).continuousOn (fun n => (h_step_hyp_2044 _).1) h_tendsto_hyp_120
    have h2 := ((h_tendsto_hyp_54.pow (abelianHeightsDef_282 g)).mul_const (∏ s, h_step_hyp_11688 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, h_step_hyp_16744, h_step_hyp_732, h_step_hyp_30540]
  obtain ⟨h₀, h_step_hyp_28646, h_step_hyp_19922, h_step_hyp_46478⟩ := absDef_164 (φ (φ₂ 0)) h_step_hyp_36816 h_step_hyp_12064
  rw [h_step_hyp_732, h_step_hyp_30540] at h_step_hyp_19922 h_step_hyp_46478
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) h_step_hyp_36816 h_step_hyp_12064
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h_step_hyp_28646
    exact hact.1.ne_zero h_step_hyp_28646.symm
  refine ⟨matrixMatrixDef_50 (β (φ (φ₂ 0))) h_step_hyp_36816, hact.2.1, h_step_hyp_61730 / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, h_step_hyp_17298 c, h_step_hyp_19922 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, h_step_hyp_46478 f, div_pow]
    field_simp

theorem polynomial_rings_eq_lem_5236 : IsPolynomialRingsEqPred1320 := by
  intro hA hR matrix_eq_zero_lem_168 hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM log_height_le_lem_26 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM log_height_le_lem_26
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact polynomial_rings_prop_of_matrix_norm_lem hA matrix_eq_zero_lem_168 hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ log_height_le_lem_26) hM hc0 hc hδ hCD hx
    hT hχ

end Arithmetic2.AbelianHeights
