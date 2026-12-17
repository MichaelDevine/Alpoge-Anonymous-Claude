module
public import Proofs.MvPolynomial.MvpolyMatrixDet47

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma of_complex_lem_226 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ (w + τ *ᵥ complexDef_594 ((M : ℤ) • m) + complexDef_594 ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (complexDef_594 ((M : ℤ) • m) ⬝ᵥ τ *ᵥ complexDef_594 ((M : ℤ) • m))) -
        2 * Real.pi * I * (complexDef_594 ((M : ℤ) • m) ⬝ᵥ w)) * aux_sym_3667 M τ w c := by
  have aux_sym_7333 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := complexDef_594 ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := complexDef_594 ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold aux_sym_3667
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with h_step_43635
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have aux_sym_6589 : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', complexDef_594]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [h_step_43635]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [h_step_43635]
  simp only [aux_sym_6589, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', h_step_43635, complexDef_594, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def matrixComplexDef_162 (D : Matrix (Fin g) (Fin g) ℂ) : auxDef_8359 g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma continuous_lem_177 : Continuous (matrixComplexDef_162 (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [matrixComplexDef_162, h, ite_true]
    fun_prop
  · simp only [matrixComplexDef_162, h, ite_false]
    fun_prop

private lemma sum_eq_of_matrix_complex_lem_10 {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, matrixComplexDef_162 D p • matrixComplexDef_129 p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [matrixComplexDef_162, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrixComplexDef_162]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [matrixComplexDef_162, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendsto_nhds_of_matrix_lem_3 (hS : matrixComplexDistDef_5) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) {w : Fin g → ℂ} (c : aux_sym_10374 g M)
    {h_step_37754 : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (h_step_37754 k).IsSymm)
    (h_step_52148 : Tendsto h_step_37754 atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => aux_sym_3667 M (h_step_37754 k) (ws k) c) atTop (𝓝 (aux_sym_3667 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
      aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => matrixComplexDef_162 (h_step_37754 k - τ)) atTop (𝓝 0) := by
    have := ((continuous_lem_177.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp h_step_52148
    have h0 : matrixComplexDef_162 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [matrixComplexDef_162]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have h_step_206 : ∀ k, matrixComplexSumDef_16 τ (matrixComplexDef_162 (h_step_37754 k - τ)) = h_step_37754 k := fun k => by
    rw [matrixComplexSumDef_16, sum_eq_of_matrix_complex_lem_10 ((hsym k).sub hτ.1)]; abel
  have h0 : matrixComplexSumDef_16 τ 0 = τ := by simp [matrixComplexSumDef_16]
  convert this using 2 with k
  · simp only [Function.comp_apply, h_step_206]
  · simp only [h0]


private lemma of_matrix_complex_lem_62 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : matrixComplexSumDef_13 c τ) : AuxNs1421 τ := by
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

private lemma matrix_complex_le_lem_9 {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ matrixComplexSumDef_13 c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have h_step_23599 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | matrixComplexSumDef_13 c τ} := by
      simp only [matrixComplexSumDef_13, Set.ofPred_and, Set.ofPred_forall]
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
    refine IsClosed.inter ?_ (IsClosed.inter h_step_23599 ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, aux_sym_6778⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans aux_sym_6778
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma norm_sum_le_of_matrix_lem_4 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ complexDef_594 ((M : ℤ) • m) - complexDef_594 ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have aux_sym_6395 : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have h_step_46113 : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ aux_sym_6395, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have h_step_50597 : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun h_step_46113 i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have h_step_52482 : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ h_step_52482] at h1
    rw [div_lt_iff₀ h_step_52482] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ complexDef_594 ((M : ℤ) • fun j => ⌊a j / M⌋) -
      complexDef_594 ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := h_step_50597 i
    simp only [Pi.sub_apply, mulVec, dotProduct, complexDef_594, Pi.smul_apply, smul_eq_mul]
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


private lemma complex_eq_of_tendsto_nhds_lem {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (aux_sym_6589 : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (aux_sym_8036 : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  have h_step_41242 : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp aux_sym_6589) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div h_step_41242 hi).congr' ?_
    filter_upwards [h_step_41242.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul aux_sym_6589)⟩

private lemma eq_of_matrix_complex_lem_26 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_step_19138 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h_step_46467 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have aux_sym_2964 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h_step_45669 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, h_step_19138, h_step_46467, aux_sym_2964, h_step_45669]
  simp

private lemma eq_of_matrix_complex_lem_33 (h_step_16885 : matrixDetComplexDef_61)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    ∃ τ₀, AuxNs1421 τ₀ ∧ matrixComplexDef_22 γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨matrixComplexDef_22 γ⁻¹ τ, (h_step_16885 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (h_step_16885 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    eq_of_matrix_complex_lem_26]

private lemma eq_of_matrix_complex_lem_208 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : aux_sym_10374 g 2) :
    ∃ c : aux_sym_10374 g M, aux_sym_3667 M τ w c = aux_sym_3667 2 τ w h := by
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
  simp only [aux_sym_3667, key]

private lemma aux_eq_lem_5441 {M : ℕ} (hM : 0 < M)
    (π : ℕ → aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : ℕ → aux_sym_10374 g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ h_step_10285, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = h_step_10285 := by
  let S : Set ((aux_sym_10374 g M ≃ aux_sym_10374 g M) × (aux_sym_10374 g M → ℂ)) :=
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

private lemma mem_of_matrix_det_lem_14 (h_step_16885 : matrixDetComplexDef_61)
    (h_step_50624 : matrixComplexDistDef_5) (h_step_9969 : matrixComplexDef_103) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c₀ τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (h_step_10285 : aux_sym_10374 g M → ℂ)
    (h_step_48321 : ∀ c, h_step_10285 c ^ (8 * M ^ 2) = 1)
    (h_step_36673 : ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
      finsetDef_323 M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (aux_sym_4336 : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : aux_sym_10374 g M),
          aux_sym_3667 M (matrixComplexDef_22 (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * h_step_10285 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * aux_sym_3667 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, AuxNs1421 (τ k))
    (h_step_35625 : ∀ k, matrixComplexSumDef_13 c₀ (matrixComplexDef_22 (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ}
    (h_step_54074 : Tendsto (fun k => Sum.elim (s k • aux_sym_5297 M (τ k))
      (r k • fun c => aux_sym_3667 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (aux_sym_10374 g M)} (hT : finsetDef_323 M T)
    (h_step_17829 : eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) :
    x ∈ matrixComplexDef_86 g M := by
  set U := fun k => Sum.elim (s k • aux_sym_5297 M (τ k))
    (r k • fun c => aux_sym_3667 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => aux_sym_4336 k (τ k) (hτ k)
  set τ' := fun k => matrixComplexDef_22 (γ k) (τ k) with h_step_6619
  have hτ' : ∀ k, AuxNs1421 (τ' k) := fun k => (h_step_16885 g _ (hγ k) _ (hτ k)).2.1
  have h_step_51304 : ∀ c, h_step_10285 c ≠ 0 := fun c h => by
    have := h_step_48321 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have h_step_27835 : ∀ c, ‖h_step_10285 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (h_step_48321 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with aux_sym_6910
  set v : ℕ → aux_sym_10374 g M → ℂ :=
    fun k c => (h_step_10285 c)⁻¹ * aux_sym_3667 M (τ' k) 0 (π₀ c) with aux_sym_6589
  have h_step_35130 : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, aux_sym_5297, matrixComplexDef_138, aux_sym_6910, aux_sym_6589,
      h_step_6619, h]
    field_simp [hσ k, h_step_51304 c]
  choose m q aux_sym_1714 using fun k => norm_sum_le_of_matrix_lem_4 hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ complexDef_594 ((M : ℤ) • m k) -
    complexDef_594 ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (complexDef_594 ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ complexDef_594 ((M : ℤ) • m k))) -
      2 * Real.pi * I * (complexDef_594 ((M : ℤ) • m k) ⬝ᵥ w k)) with h_step_53620
  set v2 : ℕ → aux_sym_10374 g M → ℂ :=
    fun k c => (h_step_10285 c)⁻¹ * aux_sym_3667 M (τ' k) (w k) (π₀ c) with aux_sym_3543
  have h_step_29447 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := of_complex_lem_226 hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ complexDef_594 ((M : ℤ) • m k) + complexDef_594 ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [h_step_6619] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, h_step_53620, aux_sym_3543]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : aux_sym_3667 M (τ k) (z k) c = (σ k * h_step_10285 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (complexDef_594 ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ complexDef_594 ((M : ℤ) • m k))) - 2 * Real.pi * I * (complexDef_594 ((M : ℤ) • m k) ⬝ᵥ
        w k)) * aux_sym_3667 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, h_step_51304 c, he]
    rw [hθ]
    field_simp [hσ k, h_step_51304 c, he]
  obtain ⟨aux_sym_5777, h_step_53770⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U h_step_54074)
  have h_step_49933 : ∀ k, ‖lam k‖ ≤ aux_sym_5777 / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (h_step_35625 k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ aux_sym_5777 :=
      (norm_le_pi_norm (U k) _).trans (h_step_53770 _ ⟨k, rfl⟩)
    rw [h_step_35130, aux_sym_6589] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, h_step_27835, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have h_step_34581 : ∀ k, eval (fun c => U k (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [mvpolyComplexFinsetDef_19, map_prod]
  have h_step_31982 : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (mvpolyComplexFinsetDef_19 T)‖ ≤
      (aux_sym_5777 / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (h_step_35625 k)).2.2 _ (h_step_36673 T hT)
    have he : eval (aux_sym_5297 M (τ' k)) (mvpolyComplexFinsetDef_19 (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, aux_sym_3667 M (τ' k) 0 (π₀ c) := by
      simp [mvpolyComplexFinsetDef_19, map_prod, aux_sym_5297, matrixComplexDef_138, Finset.prod_map]
    rw [he] at hT'
    rw [h_step_34581, norm_prod]
    simp only [h_step_35130, aux_sym_6589, norm_mul, norm_inv, h_step_27835, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h_step_49933 k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (h_step_49933 0)) _)
  have h_step_727 : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (mvpolyComplexFinsetDef_19 T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T))) := by
    have h_step_40667 : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp h_step_54074) (Sum.inl c)
    simp only [h_step_34581]
    rw [show eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [mvpolyComplexFinsetDef_19, map_prod]]
    exact tendsto_finsetProd _ fun c _ => h_step_40667 c
  set η := ‖eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T)‖ / 2 with hη
  have h_step_25833 : 0 < η := by positivity
  have aux_sym_398 : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (mvpolyComplexFinsetDef_19 T)‖ :=
    h_step_727.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_step_17829)))
  set K := (aux_sym_5777 / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have aux_sym_6778 : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [aux_sym_398] with k hk
    have h := hk.trans_le (h_step_31982 k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log h_step_25833 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have h_step_25427 : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ matrixComplexSumDef_13 c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (aux_sym_6778.mono fun k hk => ⟨(hτ' k).1, h_step_35625 k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨h_step_37754, ⟨h_step_43984, h_step_32154, -⟩, φ₁, hφ₁, h_step_24375⟩ :=
    (matrix_complex_le_lem_9 hc₀ R).tendsto_subseq' h_step_25427
  have h_step_52148 : AuxNs1421 h_step_37754 := of_matrix_complex_lem_62 hc₀ h_step_43984 h_step_32154
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖h_step_37754 i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp h_step_24375) i)) j).norm
  obtain ⟨aux_sym_7921, h_step_32377⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) aux_sym_7921 := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (aux_sym_1714 (φ₁ k)).trans (h_step_32377 ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, h_step_6995⟩ := (isCompact_closedBall (0 : Fin g → ℂ) aux_sym_7921).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have h_step_54367 : StrictMono ψ := hφ₁.comp hφ₂
  have h_step_37210 : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 h_step_37754) := h_step_24375.comp hφ₂.tendsto_atTop
  have h_step_41403 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := h_step_6995
  have h_step_8163 : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := h_step_54074.comp h_step_54367.tendsto_atTop
  have h_step_16071 : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (h_step_10285 c)⁻¹ * aux_sym_3667 M h_step_37754 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_nhds_of_matrix_lem_3 h_step_50624 h_step_52148 (π₀ c) (fun k => (hτ' _).1)
      h_step_37210 tendsto_const_nhds).const_mul _
  have aux_sym_10642 : (fun c => (h_step_10285 c)⁻¹ * aux_sym_3667 M h_step_37754 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB h_step_37754 h_step_52148 h_step_32154).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_step_51304,
      false_or] at h'
    rw [matrixComplexDef_138, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_step_35130]
    exact (tendsto_pi_nhds.mp h_step_8163) (Sum.inl c)
  obtain ⟨a, ha⟩ := complex_eq_of_tendsto_nhds_lem h_step_16071 hx1 aux_sym_10642
  have h_step_40817 : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (h_step_10285 c)⁻¹ * aux_sym_3667 M h_step_37754 ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_nhds_of_matrix_lem_3 h_step_50624 h_step_52148 (π₀ c) (fun k => (hτ' _).1)
      h_step_37210 h_step_41403).const_mul _
  have h_step_38650 : (fun c => (h_step_10285 c)⁻¹ * aux_sym_3667 M h_step_37754 ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := h_step_9969 g h_step_37754 h_step_52148 ws
    obtain ⟨c', hc'⟩ := eq_of_matrix_complex_lem_208 hM h2 h_step_37754 ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, h_step_51304,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← h_step_29447]
    exact (tendsto_pi_nhds.mp h_step_8163) (Sum.inr c)
  obtain ⟨b, hb⟩ := complex_eq_of_tendsto_nhds_lem h_step_40817 hx2 h_step_38650
  obtain ⟨τ₀, h_step_13602, h_step_28711⟩ := eq_of_matrix_complex_lem_33 h_step_16885 (hγ 0) h_step_52148
  obtain ⟨σ₀, A₀, N₀, h_step_36334, hA₀, hN₀⟩ := aux_sym_4336 0 τ₀ h_step_13602
  rw [h_step_28711] at hN₀
  have h_step_11079 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, h_step_13602, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, aux_sym_5297, matrixComplexDef_138, hx, h]
    field_simp [h_step_51304 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [h_step_11079] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [h_step_51304 c]

public theorem aux_lem_1133 : auxDef_4449 := by
  intro h_step_16885 h_step_21885 h_step_19766 h_step_50624 h_step_23692 h_step_9969 g
  obtain ⟨c₀, hc₀, h_step_23599⟩ := h_step_21885 g
  obtain ⟨M₁, hM₁⟩ := h_step_23692 g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, h_step_17829⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, h_step_54074⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ h_step_35625 using fun k => h_step_23599 (τ k) (hτ k)
  choose π ζ hζ h_step_36673 aux_sym_4336 using fun k => h_step_19766 g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, h_step_10285, h_step_49401⟩ := aux_eq_lem_5441 hM π ζ hζ
  rw [show u = _ from funext hu] at h_step_54074
  refine mem_of_matrix_det_lem_14 h_step_16885 h_step_50624 h_step_9969 hc₀ hM h2 hδ hB π₀ h_step_10285
    (fun c => (h_step_49401 0).2 ▸ hζ (φ 0) c) (fun T hT => (h_step_49401 0).1 ▸ h_step_36673 (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => h_step_35625 (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (h_step_54074.comp hφ.tendsto_atTop) hT h_step_17829
  rw [← (h_step_49401 k).1, ← (h_step_49401 k).2]
  exact aux_sym_4336 (φ k)

end aux_sym_5167.aux_sym_6953
