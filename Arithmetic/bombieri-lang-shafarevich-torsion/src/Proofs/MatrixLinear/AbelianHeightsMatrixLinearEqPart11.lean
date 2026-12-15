module
public import Proofs.PolynomialRings.AbelianHeightsMatrix878

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma matrix_linear_eq_of_matrix_lem_414 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 M τ (w + τ *ᵥ matrixDef_858 ((M : ℤ) • m) + matrixDef_858 ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (matrixDef_858 ((M : ℤ) • m) ⬝ᵥ τ *ᵥ matrixDef_858 ((M : ℤ) • m))) -
        2 * Real.pi * I * (matrixDef_858 ((M : ℤ) • m) ⬝ᵥ w)) * matrixDef_362 M τ w c := by
  have prop_fld_1538 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := matrixDef_858 ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := matrixDef_858 ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold matrixDef_362
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with h_step_hyp_49306
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have core_arithmetic_eq_lem_15176 : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', matrixDef_858]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [h_step_hyp_49306]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [h_step_hyp_49306]
  simp only [core_arithmetic_eq_lem_15176, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', h_step_hyp_49306, matrixDef_858, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def matrixSumMatrixDef_24 (D : Matrix (Fin g) (Fin g) ℂ) : matrixDef_580 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma cont_matrix_sum_eq_lem_2 : Continuous (matrixSumMatrixDef_24 (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [matrixSumMatrixDef_24, h, ite_true]
    fun_prop
  · simp only [matrixSumMatrixDef_24, h, ite_false]
    fun_prop

private lemma polynomial_rings_eq_of_matrix_sum_lem {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, matrixSumMatrixDef_24 D p • matrixDef_632 p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixDef_632, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [matrixSumMatrixDef_24, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrixSumMatrixDef_24]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [matrixSumMatrixDef_24, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendsto_eq_of_matrix_lem_2 (hS : IsMatrixNormExistsPred8) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {w : Fin g → ℂ} (c : CoreArithmeticNs3768 g M)
    {h_matrix_hyp_54 : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (h_matrix_hyp_54 k).IsSymm)
    (h_mem_hyp_4058 : Tendsto h_matrix_hyp_54 atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => matrixDef_362 M (h_matrix_hyp_54 k) (ws k) c) atTop (𝓝 (matrixDef_362 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (matrixDef_580 g → ℂ) × (Fin g → ℂ) =>
      matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => matrixSumMatrixDef_24 (h_matrix_hyp_54 k - τ)) atTop (𝓝 0) := by
    have := ((cont_matrix_sum_eq_lem_2.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp h_mem_hyp_4058
    have h0 : matrixSumMatrixDef_24 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [matrixSumMatrixDef_24]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have h_step_hyp_260 : ∀ k, matrixSumMatrixDef_22 τ (matrixSumMatrixDef_24 (h_matrix_hyp_54 k - τ)) = h_matrix_hyp_54 k := fun k => by
    rw [matrixSumMatrixDef_22, polynomial_rings_eq_of_matrix_sum_lem ((hsym k).sub hτ.1)]; abel
  have h0 : matrixSumMatrixDef_22 τ 0 = τ := by simp [matrixSumMatrixDef_22]
  convert this using 2 with k
  · simp only [Function.comp_apply, h_step_hyp_260]
  · simp only [h0]


private lemma matrix_linear_prop_of_matrix_lem_148 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : IsMatrixAbsSumLePred c τ) : Siegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma compact_matrix_abs_le_lem {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsMatrixAbsSumLePred c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have h_step_hyp_26672 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | IsMatrixAbsSumLePred c τ} := by
      simp only [IsMatrixAbsSumLePred, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter h_step_hyp_26672 ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, matrix_linear_mem_lem_1702⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans matrix_linear_mem_lem_1702
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma norm_sum_le_of_matrix_lem {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ matrixDef_858 ((M : ℤ) • m) - matrixDef_858 ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have diff_det_eq_of_matrix_lem_6 : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have h_step_hyp_52078 : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have h_sum_hyp_328 : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun h_step_hyp_52078 i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ h_lt_hyp_2154] at h1
    rw [div_lt_iff₀ h_lt_hyp_2154] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ matrixDef_858 ((M : ℤ) • fun j => ⌊a j / M⌋) -
      matrixDef_858 ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := h_sum_hyp_328 i
    simp only [Pi.sub_apply, mulVec, dotProduct, matrixDef_858, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma matrix_linear_eq_of_tendsto_lem_12 {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (core_arithmetic_eq_lem_15176 : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (coeff_ne_zero_of_val_lem : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  have h_eq_hyp_7176 : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp core_arithmetic_eq_lem_15176) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div h_eq_hyp_7176 hi).congr' ?_
    filter_upwards [h_eq_hyp_7176.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul core_arithmetic_eq_lem_15176)⟩

private lemma matrix_eq_lem_352 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_eq_hyp_3380 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h_eq_hyp_8098 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have artin_galois_ne_zero_lem_184 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h_step_hyp_51572 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, h_eq_hyp_3380, h_eq_hyp_8098, artin_galois_ne_zero_lem_184, h_step_hyp_51572]
  simp

private lemma matrix_linear_exists_of_matrix_lem_8 (h_step_hyp_19088 : IsMatrixDetMemPred8)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ τ₀, Siegel τ₀ ∧ matrixMatrixDef_50 γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨matrixMatrixDef_50 γ⁻¹ τ, (h_step_hyp_19088 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (h_step_hyp_19088 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    matrix_eq_lem_352]

private lemma matrix_linear_eq_of_matrix_lem_964 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : CoreArithmeticNs3768 g 2) :
    ∃ c : CoreArithmeticNs3768 g M, matrixDef_362 M τ w c = matrixDef_362 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [matrixDef_362, key]

private lemma matrix_linear_eq_lem_4588 {M : ℕ} (hM : 0 < M)
    (π : ℕ → CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : ℕ → CoreArithmeticNs3768 g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ h_step_hyp_11688, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = h_step_hyp_11688 := by
  let S : Set ((CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma matrix_linear_prop_of_matrix_exp_lem_2 (h_step_hyp_19088 : IsMatrixDetMemPred8)
    (h_step_hyp_57186 : IsMatrixNormExistsPred8) (h_step_hyp_11352 : IsMatrixExistsPred122) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c₀ τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (h_step_hyp_11688 : CoreArithmeticNs3768 g M → ℂ)
    (h_norm_hyp_150 : ∀ c, h_step_hyp_11688 c ^ (8 * M ^ 2) = 1)
    (h_step_hyp_41560 : ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
      IsMvpolyPolyAbsLtPred M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (sumDef_264 : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M),
          matrixDef_362 M (matrixMatrixDef_50 (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * h_step_hyp_11688 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * matrixDef_362 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, Siegel (τ k))
    (h_step_hyp_40360 : ∀ k, IsMatrixAbsSumLePred c₀ (matrixMatrixDef_50 (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ}
    (h_step_hyp_61118 : Tendsto (fun k => Sum.elim (s k • matrixDef_484 M (τ k))
      (r k • fun c => matrixDef_362 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (CoreArithmeticNs3768 g M)} (hT : IsMvpolyPolyAbsLtPred M T)
    (h_step_hyp_20156 : eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) :
    x ∈ IsMvpolyPolyIdealExistsPred84 g M := by
  set U := fun k => Sum.elim (s k • matrixDef_484 M (τ k))
    (r k • fun c => matrixDef_362 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => sumDef_264 k (τ k) (hτ k)
  set τ' := fun k => matrixMatrixDef_50 (γ k) (τ k) with h_step_hyp_7552
  have hτ' : ∀ k, Siegel (τ' k) := fun k => (h_step_hyp_19088 g _ (hγ k) _ (hτ k)).2.1
  have h_ne_zero_hyp_1912 : ∀ c, h_step_hyp_11688 c ≠ 0 := fun c h => by
    have := h_norm_hyp_150 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_norm_hyp_84 : ∀ c, ‖h_step_hyp_11688 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (h_norm_hyp_150 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with val_fld_4140
  set v : ℕ → CoreArithmeticNs3768 g M → ℂ :=
    fun k c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M (τ' k) 0 (π₀ c) with core_arithmetic_eq_lem_15176
  have h_eq_hyp_6100 : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, matrixDef_484, matrixDef_668, val_fld_4140, core_arithmetic_eq_lem_15176,
      h_step_hyp_7552, h]
    field_simp [hσ k, h_ne_zero_hyp_1912 c]
  choose m q matrix_linear_iff_lem_194 using fun k => norm_sum_le_of_matrix_lem hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ matrixDef_858 ((M : ℤ) • m k) -
    matrixDef_858 ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (matrixDef_858 ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ matrixDef_858 ((M : ℤ) • m k))) -
      2 * Real.pi * I * (matrixDef_858 ((M : ℤ) • m k) ⬝ᵥ w k)) with h_eq_hyp_9392
  set v2 : ℕ → CoreArithmeticNs3768 g M → ℂ :=
    fun k c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M (τ' k) (w k) (π₀ c) with matrix_linear_eq_lem_4296
  have h_mem_hyp_2252 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := matrix_linear_eq_of_matrix_lem_414 hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ matrixDef_858 ((M : ℤ) • m k) + matrixDef_858 ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [h_step_hyp_7552] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, h_eq_hyp_9392, matrix_linear_eq_lem_4296]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : matrixDef_362 M (τ k) (z k) c = (σ k * h_step_hyp_11688 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (matrixDef_858 ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ matrixDef_858 ((M : ℤ) • m k))) - 2 * Real.pi * I * (matrixDef_858 ((M : ℤ) • m k) ⬝ᵥ
        w k)) * matrixDef_362 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, h_ne_zero_hyp_1912 c, he]
    rw [hθ]
    field_simp [hσ k, h_ne_zero_hyp_1912 c, he]
  obtain ⟨MatrixLinearNs1492, h_ne_zero_hyp_2002⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U h_step_hyp_61118)
  have h_norm_le_hyp_148 : ∀ k, ‖lam k‖ ≤ MatrixLinearNs1492 / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (h_step_hyp_40360 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ MatrixLinearNs1492 :=
      (norm_le_pi_norm (U k) _).trans (h_ne_zero_hyp_2002 _ ⟨k, rfl⟩)
    rw [h_eq_hyp_6100, core_arithmetic_eq_lem_15176] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, h_norm_hyp_84, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_norm_hyp_100 : ∀ k, eval (fun c => U k (Sum.inl c)) (mvpolyPolyProdDef_52 T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [mvpolyPolyProdDef_52, map_prod]
  have h_norm_hyp_94 : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (mvpolyPolyProdDef_52 T)‖ ≤
      (MatrixLinearNs1492 / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (h_step_hyp_40360 k)).2.2 _ (h_step_hyp_41560 T hT)
    have he : eval (matrixDef_484 M (τ' k)) (mvpolyPolyProdDef_52 (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, matrixDef_362 M (τ' k) 0 (π₀ c) := by
      simp [mvpolyPolyProdDef_52, map_prod, matrixDef_484, matrixDef_668, Finset.prod_map]
    rw [he] at hT'
    rw [h_norm_hyp_100, norm_prod]
    simp only [h_eq_hyp_6100, core_arithmetic_eq_lem_15176, norm_mul, norm_inv, h_norm_hyp_84, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h_norm_le_hyp_148 k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h_norm_le_hyp_148 0)) _)
  have h_tendsto_hyp_4 : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (mvpolyPolyProdDef_52 T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T))) := by
    have h_step_hyp_46074 : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp h_step_hyp_61118) (Sum.inl c)
    simp only [h_norm_hyp_100]
    rw [show eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [mvpolyPolyProdDef_52, map_prod]]
    exact tendsto_finsetProd _ fun c _ => h_step_hyp_46074 c
  set η := ‖eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T)‖ / 2 with hη
  have h_lt_hyp_1032 : 0 < η := by positivity
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (mvpolyPolyProdDef_52 T)‖ :=
    h_tendsto_hyp_4.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_step_hyp_20156)))
  set K := (MatrixLinearNs1492 / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have matrix_linear_mem_lem_1702 : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with k hk
    have h := hk.trans_le (h_norm_hyp_94 k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log h_lt_hyp_1032 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have h_frequently_hyp : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsMatrixAbsSumLePred c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (matrix_linear_mem_lem_1702.mono fun k hk => ⟨(hτ' k).1, h_step_hyp_40360 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨h_matrix_hyp_54, ⟨h_step_hyp_49680, h_step_hyp_36440, -⟩, φ₁, hφ₁, h_step_hyp_27560⟩ :=
    (compact_matrix_abs_le_lem hc₀ R).tendsto_subseq' h_frequently_hyp
  have h_mem_hyp_4058 : Siegel h_matrix_hyp_54 := matrix_linear_prop_of_matrix_lem_148 hc₀ h_step_hyp_49680 h_step_hyp_36440
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖h_matrix_hyp_54 i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_step_hyp_27560) i)) j).norm
  obtain ⟨val_lt_lem_206, h_mem_hyp_2510⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) val_lt_lem_206 := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (matrix_linear_iff_lem_194 (φ₁ k)).trans (h_mem_hyp_2510 ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, h_step_hyp_7962⟩ := (isCompact_closedBall (0 : Fin g → ℂ) val_lt_lem_206).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have h_step_hyp_61440 : StrictMono ψ := hφ₁.comp hφ₂
  have h_tendsto_hyp_94 : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 h_matrix_hyp_54) := h_step_hyp_27560.comp hφ₂.tendsto_atTop
  have h_tendsto_hyp_114 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := h_step_hyp_7962
  have h_tendsto_hyp_14 : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := h_step_hyp_61118.comp h_step_hyp_61440.tendsto_atTop
  have h_tendsto_hyp_34 : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M h_matrix_hyp_54 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_eq_of_matrix_lem_2 h_step_hyp_57186 h_mem_hyp_4058 (π₀ c) (fun k => (hτ' _).1)
      h_tendsto_hyp_94 tendsto_const_nhds).const_mul _
  have abs_sum_le_lem_246 : (fun c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M h_matrix_hyp_54 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB h_matrix_hyp_54 h_mem_hyp_4058 h_step_hyp_36440).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_ne_zero_hyp_1912,
      false_or] at h'
    rw [matrixDef_668, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_eq_hyp_6100]
    exact (tendsto_pi_nhds.mp h_tendsto_hyp_14) (Sum.inl c)
  obtain ⟨a, ha⟩ := matrix_linear_eq_of_tendsto_lem_12 h_tendsto_hyp_34 hx1 abs_sum_le_lem_246
  have h_tendsto_hyp_108 : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M h_matrix_hyp_54 ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_eq_of_matrix_lem_2 h_step_hyp_57186 h_mem_hyp_4058 (π₀ c) (fun k => (hτ' _).1)
      h_tendsto_hyp_94 h_tendsto_hyp_114).const_mul _
  have h_ne_zero_hyp_1388 : (fun c => (h_step_hyp_11688 c)⁻¹ * matrixDef_362 M h_matrix_hyp_54 ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := h_step_hyp_11352 g h_matrix_hyp_54 h_mem_hyp_4058 ws
    obtain ⟨c', hc'⟩ := matrix_linear_eq_of_matrix_lem_964 hM h2 h_matrix_hyp_54 ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_ne_zero_hyp_1912,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_mem_hyp_2252]
    exact (tendsto_pi_nhds.mp h_tendsto_hyp_14) (Sum.inr c)
  obtain ⟨b, hb⟩ := matrix_linear_eq_of_tendsto_lem_12 h_tendsto_hyp_108 hx2 h_ne_zero_hyp_1388
  obtain ⟨τ₀, h_step_hyp_15398, h_step_hyp_32582⟩ := matrix_linear_exists_of_matrix_lem_8 h_step_hyp_19088 (hγ 0) h_mem_hyp_4058
  obtain ⟨σ₀, A₀, N₀, h_step_hyp_41162, hA₀, hN₀⟩ := sumDef_264 0 τ₀ h_step_hyp_15398
  rw [h_step_hyp_32582] at hN₀
  have h_step_hyp_12548 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, h_step_hyp_15398, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, matrixDef_484, matrixDef_668, hx, h]
    field_simp [h_ne_zero_hyp_1912 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [h_step_hyp_12548] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [h_ne_zero_hyp_1912 c]

public theorem matrix_linear_eq_lem_444 : IsPolynomialRingsEqPred486 := by
  intro h_step_hyp_19088 h_step_hyp_24732 h_le_hyp_5486 h_step_hyp_57186 h_step_hyp_26796 h_step_hyp_11352 g
  obtain ⟨c₀, hc₀, h_step_hyp_26672⟩ := h_step_hyp_24732 g
  obtain ⟨M₁, hM₁⟩ := h_step_hyp_26796 g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, h_step_hyp_20156⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, h_step_hyp_61118⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ h_step_hyp_40360 using fun k => h_step_hyp_26672 (τ k) (hτ k)
  choose π ζ hζ h_step_hyp_41560 sumDef_264 using fun k => h_le_hyp_5486 g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, h_step_hyp_11688, h_step_hyp_55778⟩ := matrix_linear_eq_lem_4588 hM π ζ hζ
  rw [show u = _ from funext hu] at h_step_hyp_61118
  refine matrix_linear_prop_of_matrix_exp_lem_2 h_step_hyp_19088 h_step_hyp_57186 h_step_hyp_11352 hc₀ hM h2 hδ hB π₀ h_step_hyp_11688
    (fun c => (h_step_hyp_55778 0).2 ▸ hζ (φ 0) c) (fun T hT => (h_step_hyp_55778 0).1 ▸ h_step_hyp_41560 (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => h_step_hyp_40360 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (h_step_hyp_61118.comp hφ.tendsto_atTop) hT h_step_hyp_20156
  rw [← (h_step_hyp_55778 k).1, ← (h_step_hyp_55778 k).2]
  exact sumDef_264 (φ k)

end Arithmetic2.AbelianHeights
