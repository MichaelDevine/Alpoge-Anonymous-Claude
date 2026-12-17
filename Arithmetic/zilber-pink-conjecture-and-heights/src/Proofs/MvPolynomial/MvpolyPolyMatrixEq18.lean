module
public import Proofs.MvPolynomial.MvpolyMatrixDet27

public import Proofs.MvPolynomial.MvpolyMatrixDet71

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

private theorem aux_eq_lem_5441 {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, h_step_17733⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, h_step_17733⟩

private theorem eq_of_matrix_complex_lem_26 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 1 τ = τ := by
  have h_step_11541 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have h_step_11716 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, h_step_11541, h12, h21, h_step_11716]

private theorem of_matrix_complex_lem_28 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (h_step_23599 : ∀ k, matrixComplexSumDef_13 c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : AuxNs1421 σ := by
  have aux_sym_6739 : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (aux_sym_6739 i i) fun k => (h_step_23599 k).1 i
  have h_step_30468 : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (aux_sym_6739 i i).mul_const _)) ?_
      fun k => (h_step_23599 k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (aux_sym_6739 i j).mul tendsto_const_nhds)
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
    nlinarith [h_step_30468 m]

private noncomputable def auxDef_10787 {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : auxDef_8359 g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem sum_eq_of_matrix_complex_lem_4 {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, auxDef_10787 Δ p • matrixComplexDef_129 p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [auxDef_10787]
        ring
      · simp [auxDef_10787, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ aux_sym_8036
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact aux_sym_8036 rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact aux_sym_8036 rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [auxDef_10787, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ aux_sym_8036
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact aux_sym_8036 rfl
      simp [h1, h2]
    · simp

private theorem tendsto_nhds_of_matrix_lem_12 {g M : ℕ} (hsmooth : matrixComplexDistDef_4)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : AuxNs1421 σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : aux_sym_10374 g M) :
    Tendsto (fun k => matrixComplexDef_138 M (τ k) c) atTop (𝓝 (matrixComplexDef_138 M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => auxDef_10787 (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold auxDef_10787
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have h_step_41279 : matrixComplexSumDef_16 σ 0 = σ := by simp [matrixComplexSumDef_16]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, h_step_41279] at h
  refine h.congr fun k => ?_
  rw [matrixComplexSumDef_16, sum_eq_of_matrix_complex_lem_4 ((hsymm k).sub hσ.1), add_sub_cancel]

private def matrixComplexNormDef_5 (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
    (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
    (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
    ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
      ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem matrix_complex_eq_of_tendsto_lem {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : matrixComplexDistDef_4) (aux_sym_7917 : matrixComplexNormDef_5 g M c C δ)
    (π : aux_sym_10374 g M ≃ aux_sym_10374 g M) {ζ : aux_sym_10374 g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (aux_sym_10374 g M)}
    (h_step_36673 : finsetDef_323 M (T.map π.toEmbedding))
    {u : ℕ → aux_sym_10374 g M → ℂ} {x : aux_sym_10374 g M → ℂ}
    (h_step_54074 : Tendsto u atTop (𝓝 x)) (h_step_14262 : eval x (mvpolyComplexFinsetDef_19 T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, AuxNs1421 (σ n))
    (h_step_34771 : ∀ n, matrixComplexSumDef_13 c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * matrixComplexDef_138 M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * matrixComplexDef_138 M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u h_step_54074)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have h_step_6099 : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖matrixComplexDef_138 M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (aux_sym_7917 _ (hσ n) (h_step_34771 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖matrixComplexDef_138 M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := h_step_6099 _ _
  have h_step_34581 : ∀ n, ‖eval (u n) (mvpolyComplexFinsetDef_19 T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (aux_sym_5297 M (σ n)) (mvpolyComplexFinsetDef_19 (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (mvpolyComplexFinsetDef_19 T)‖ / 2 with h_step_55017
  have hη : 0 < η := half_pos (norm_pos_iff.mpr h_step_14262)
  have aux_sym_398 : ∀ᶠ n in atTop, η < ‖eval (u n) (mvpolyComplexFinsetDef_19 T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (mvpolyComplexFinsetDef_19 T)‖) atTop
        (𝓝 ‖eval x (mvpolyComplexFinsetDef_19 T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp h_step_54074).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_step_14262)))
  set K := (B / δ) ^ T.card * C with h_step_23840
  set R := K / (η * δ) with h_step_40938
  have aux_sym_6778 : ∀ n, η < ‖eval (u n) (mvpolyComplexFinsetDef_19 T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (aux_sym_7917 _ (hσ n) (h_step_34771 n)).2.2 _ h_step_36673
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (mvpolyComplexFinsetDef_19 T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (aux_sym_5297 M (σ n)) (mvpolyComplexFinsetDef_19 (T.map π.toEmbedding))‖ :=
        h_step_34581 n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [h_step_23840, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [h_step_40938, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with h_step_19755
  have h_step_1308 : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((h_step_34771 n).1 k)) (Finset.mem_univ i)).trans ht
    have aux_sym_6739 : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((h_step_34771 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((h_step_34771 n).2.2.2 i j) aux_sym_6739
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have h_step_25427 : ∃ᶠ n in atTop, w n ∈ S := (aux_sym_398.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (h_step_1308 n (aux_sym_6778 n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' h_step_25427
  have h_step_22778 : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have h_step_34172 : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : AuxNs1421 (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    of_matrix_complex_lem_28 hc (fun k => (hσ (ψ k)).1) (fun k => h_step_34771 (ψ k)) h_step_34172
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (h_step_54074.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * matrixComplexDef_138 M σ' (π c')))) := by
    simp only [hu]
    exact h_step_22778.mul (tendsto_const_nhds.mul
      (tendsto_nhds_of_matrix_lem_12 hsmooth hσ' (fun k => (hσ (ψ k)).1) h_step_34172 _))
  exact tendsto_nhds_unique h1 h2

public theorem aux_lem_20173 : AuxNs6654.auxDef_700 := by
  intro c₀ L hact h_step_23599 h_step_11660 hsmooth h_step_23750 g
  obtain ⟨hc, h_step_37420⟩ := h_step_23599 g
  have hM₁ := h_step_23750 g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc h_step_37420 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, h_step_14262⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have h_step_2764 : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, aux_sym_7917⟩ := hM₁ M h_step_2764
  obtain ⟨u, hu, h_step_54074⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam aux_sym_6910 using hu
  choose γ hγ h_step_52539 using fun n => h_step_37420 (τ n) (hτ n)
  choose π ζ hζ h_step_36673 hspec using fun n => h_step_11660 g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', matrixComplexDef_138 M (matrixComplexDef_22 (γ n) (τ n)) (π n c') =
      s n * ζ n c' * matrixComplexDef_138 M (τ n) c' := fun n c' => by
    simpa [matrixComplexDef_138] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, h_step_10285⟩, φ, hφ, h_step_29361⟩ :=
    aux_eq_lem_5441 fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have h_step_43859 : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (h_step_29361 n)
  have h_step_18436 : ∀ n c', ζ (φ n) c' = h_step_10285 c' := fun n c' =>
    congrArg (fun p : (aux_sym_10374 g M ≃ aux_sym_10374 g M) × (aux_sym_10374 g M → S) =>
      (p.2 c' : ℂ)) (h_step_29361 n)
  have h_step_48321 : ∀ c', ‖(h_step_10285 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (h_step_10285 c').2 hpos.ne'
  have h_step_33689 : ∀ c', (h_step_10285 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using h_step_48321 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((h_step_10285 c' : ℂ)⁻¹ * matrixComplexDef_138 M (matrixComplexDef_22 (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [aux_sym_6910, ← h_step_43859 n, hθ, h_step_18436]
      have h1 := hs (φ n)
      have h2 := h_step_33689 c'
      simp only [Pi.smul_apply, smul_eq_mul, aux_sym_5297]
      field_simp
  have h_step_37293 : finsetDef_323 M (T.map π₀.toEmbedding) := by
    simpa only [h_step_43859 0] using h_step_36673 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := matrix_complex_eq_of_tendsto_lem hc hδ hsmooth aux_sym_7917 π₀ h_step_48321 h_step_37293
    (h_step_54074.comp hφ.tendsto_atTop) h_step_14262 (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => h_step_52539 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, h_step_45830, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have aux_sym_3753 : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have h_step_14939 : matrixComplexDef_22 (γ (φ 0)) (matrixComplexDef_22 (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), aux_sym_3753, eq_of_matrix_complex_lem_26]
  obtain ⟨s'', A'', N'', hs'', -, h_step_51967⟩ := hspec (φ 0) _ h_step_45830
  refine ⟨_, h_step_45830, μ' * s'', funext fun c' => ?_⟩
  have h := h_step_51967 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, h_step_14939, h_step_43859,
    h_step_18436] at h
  rw [hx' c']
  change μ' * ((h_step_10285 c' : ℂ)⁻¹ * aux_sym_3667 M σ' 0 (π₀ c')) =
    μ' * s'' * aux_sym_3667 M (matrixComplexDef_22 (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := h_step_33689 c'
  field_simp

end aux_sym_5167.aux_sym_6953
