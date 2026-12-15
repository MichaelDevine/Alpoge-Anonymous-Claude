module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd

public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

private theorem matrix_linear_eq_lem_4588 {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, h_step_hyp_20040⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, h_step_hyp_20040⟩

private theorem matrix_eq_lem_352 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 1 τ = τ := by
  have h_step_hyp_13094 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have h_step_hyp_13280 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, h_step_hyp_13094, h12, h21, h_step_hyp_13280]

private theorem matrix_linear_prop_of_matrix_tendsto_lem {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (h_step_hyp_26672 : ∀ k, IsMatrixAbsSumLePred c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : Siegel σ := by
  have core_arithmetic_eq_of_has_deriv_lem : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (core_arithmetic_eq_of_has_deriv_lem i i) fun k => (h_step_hyp_26672 k).1 i
  have h_step_hyp_34564 : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (core_arithmetic_eq_of_has_deriv_lem i i).mul_const _)) ?_
      fun k => (h_step_hyp_26672 k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (core_arithmetic_eq_of_has_deriv_lem i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [h_step_hyp_34564 m]

private noncomputable def matrixDef_748 {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : matrixDef_580 g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem sum_eq_of_matrix_lem_42 {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, matrixDef_748 Δ p • matrixDef_632 p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixDef_632, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [matrixDef_748]
        ring
      · simp [matrixDef_748, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ coeff_ne_zero_of_val_lem
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact coeff_ne_zero_of_val_lem rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [matrixDef_748, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ coeff_ne_zero_of_val_lem
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact coeff_ne_zero_of_val_lem rfl
      simp [h1, h2]
    · simp

private theorem tendsto_eq_of_matrix_lem_12 {g M : ℕ} (hsmooth : IsMatrixNormExistsPred6)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : Siegel σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : CoreArithmeticNs3768 g M) :
    Tendsto (fun k => matrixDef_668 M (τ k) c) atTop (𝓝 (matrixDef_668 M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => matrixDef_748 (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold matrixDef_748
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have h_le_hyp_11494 : matrixSumMatrixDef_22 σ 0 = σ := by simp [matrixSumMatrixDef_22]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, h_le_hyp_11494] at h
  refine h.congr fun k => ?_
  rw [matrixSumMatrixDef_22, sum_eq_of_matrix_lem_42 ((hsymm k).sub hσ.1), add_sub_cancel]

private def IsMatrixExpNormExistsPred (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
    (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
    (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
    ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
      ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem matrix_linear_prop_of_matrix_tendsto_lem_2 {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : IsMatrixNormExistsPred6) (supp_coeff_le_of_mvpoly_poly_lem_80 : IsMatrixExpNormExistsPred g M c C δ)
    (π : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) {ζ : CoreArithmeticNs3768 g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (CoreArithmeticNs3768 g M)}
    (h_step_hyp_41560 : IsMvpolyPolyAbsLtPred M (T.map π.toEmbedding))
    {u : ℕ → CoreArithmeticNs3768 g M → ℂ} {x : CoreArithmeticNs3768 g M → ℂ}
    (h_step_hyp_61118 : Tendsto u atTop (𝓝 x)) (h_step_hyp_16180 : eval x (mvpolyPolyProdDef_52 T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, Siegel (σ n))
    (h_cont_hyp_160 : ∀ n, IsMatrixAbsSumLePred c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * matrixDef_668 M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, Siegel σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * matrixDef_668 M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h_step_hyp_61118)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have h_le_hyp_1628 : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖matrixDef_668 M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (supp_coeff_le_of_mvpoly_poly_lem_80 _ (hσ n) (h_cont_hyp_160 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖matrixDef_668 M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := h_le_hyp_1628 _ _
  have h_norm_hyp_100 : ∀ n, ‖eval (u n) (mvpolyPolyProdDef_52 T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (matrixDef_484 M (σ n)) (mvpolyPolyProdDef_52 (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [mvpolyPolyProdDef_52, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (mvpolyPolyProdDef_52 T)‖ / 2 with h_step_hyp_62146
  have hη : 0 < η := half_pos (norm_pos_iff.mpr h_step_hyp_16180)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n in atTop, η < ‖eval (u n) (mvpolyPolyProdDef_52 T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (mvpolyPolyProdDef_52 T)‖) atTop
        (𝓝 ‖eval x (mvpolyPolyProdDef_52 T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp h_step_hyp_61118).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_step_hyp_16180)))
  set K := (B / δ) ^ T.card * C with h_step_hyp_26958
  set R := K / (η * δ) with h_eq_hyp_7114
  have matrix_linear_mem_lem_1702 : ∀ n, η < ‖eval (u n) (mvpolyPolyProdDef_52 T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (supp_coeff_le_of_mvpoly_poly_lem_80 _ (hσ n) (h_cont_hyp_160 n)).2.2 _ h_step_hyp_41560
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (mvpolyPolyProdDef_52 T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (matrixDef_484 M (σ n)) (mvpolyPolyProdDef_52 (T.map π.toEmbedding))‖ :=
        h_norm_hyp_100 n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [h_step_hyp_26958, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [h_eq_hyp_7114, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with h_step_hyp_22344
  have h_step_hyp_1538 : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((h_cont_hyp_160 n).1 k)) (Finset.mem_univ i)).trans ht
    have core_arithmetic_eq_of_has_deriv_lem : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((h_cont_hyp_160 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((h_cont_hyp_160 n).2.2.2 i j) core_arithmetic_eq_of_has_deriv_lem
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have h_frequently_hyp : ∃ᶠ n in atTop, w n ∈ S := (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (h_step_hyp_1538 n (matrix_linear_mem_lem_1702 n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' h_frequently_hyp
  have h_tendsto_hyp_54 : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have h_tendsto_hyp_88 : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : Siegel (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    matrix_linear_prop_of_matrix_tendsto_lem hc (fun k => (hσ (ψ k)).1) (fun k => h_cont_hyp_160 (ψ k)) h_tendsto_hyp_88
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (h_step_hyp_61118.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * matrixDef_668 M σ' (π c')))) := by
    simp only [hu]
    exact h_tendsto_hyp_54.mul (tendsto_const_nhds.mul
      (tendsto_eq_of_matrix_lem_12 hsmooth hσ' (fun k => (hσ (ψ k)).1) h_tendsto_hyp_88 _))
  exact tendsto_nhds_unique h1 h2

public theorem matrix_linear_eq_lem_8576 : CoreArithmeticNs3868.IsMatrixLinearEqPred60 := by
  intro c₀ L hact h_step_hyp_26672 h_not_hyp_46 hsmooth h_le_hyp_6628 g
  obtain ⟨hc, h_step_hyp_42400⟩ := h_step_hyp_26672 g
  have hM₁ := h_le_hyp_6628 g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc h_step_hyp_42400 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, h_step_hyp_16180⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have h_le_hyp_750 : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hM₁ M h_le_hyp_750
  obtain ⟨u, hu, h_step_hyp_61118⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam val_fld_4140 using hu
  choose γ hγ h_step_hyp_59380 using fun n => h_step_hyp_42400 (τ n) (hτ n)
  choose π ζ hζ h_step_hyp_41560 hspec using fun n => h_not_hyp_46 g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', matrixDef_668 M (matrixMatrixDef_50 (γ n) (τ n)) (π n c') =
      s n * ζ n c' * matrixDef_668 M (τ n) c' := fun n c' => by
    simpa [matrixDef_668] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, h_step_hyp_11688⟩, φ, hφ, h_log_eq_hyp_18⟩ :=
    matrix_linear_eq_lem_4588 fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have h_step_hyp_49538 : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (h_log_eq_hyp_18 n)
  have h_step_hyp_20836 : ∀ n c', ζ (φ n) c' = h_step_hyp_11688 c' := fun n c' =>
    congrArg (fun p : (CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → S) =>
      (p.2 c' : ℂ)) (h_log_eq_hyp_18 n)
  have h_norm_hyp_150 : ∀ c', ‖(h_step_hyp_11688 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (h_step_hyp_11688 c').2 hpos.ne'
  have h_step_hyp_38144 : ∀ c', (h_step_hyp_11688 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using h_norm_hyp_150 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((h_step_hyp_11688 c' : ℂ)⁻¹ * matrixDef_668 M (matrixMatrixDef_50 (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [val_fld_4140, ← h_step_hyp_49538 n, hθ, h_step_hyp_20836]
      have h1 := hs (φ n)
      have h2 := h_step_hyp_38144 c'
      simp only [Pi.smul_apply, smul_eq_mul, matrixDef_484]
      field_simp
  have h_step_hyp_42274 : IsMvpolyPolyAbsLtPred M (T.map π₀.toEmbedding) := by
    simpa only [h_step_hyp_49538 0] using h_step_hyp_41560 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := matrix_linear_prop_of_matrix_tendsto_lem_2 hc hδ hsmooth supp_coeff_le_of_mvpoly_poly_lem_80 π₀ h_norm_hyp_150 h_step_hyp_42274
    (h_step_hyp_61118.comp hφ.tendsto_atTop) h_step_hyp_16180 (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => h_step_hyp_59380 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, h_step_hyp_51768, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have matrix_linear_le_lem_796 : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have h_step_hyp_16948 : matrixMatrixDef_50 (γ (φ 0)) (matrixMatrixDef_50 (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), matrix_linear_le_lem_796, matrix_eq_lem_352]
  obtain ⟨s'', A'', N'', hs'', -, h_eq_hyp_9088⟩ := hspec (φ 0) _ h_step_hyp_51768
  refine ⟨_, h_step_hyp_51768, μ' * s'', funext fun c' => ?_⟩
  have h := h_eq_hyp_9088 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, h_step_hyp_16948, h_step_hyp_49538,
    h_step_hyp_20836] at h
  rw [hx' c']
  change μ' * ((h_step_hyp_11688 c' : ℂ)⁻¹ * matrixDef_362 M σ' 0 (π₀ c')) =
    μ' * s'' * matrixDef_362 M (matrixMatrixDef_50 (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := h_step_hyp_38144 c'
  field_simp

end Arithmetic2.AbelianHeights
