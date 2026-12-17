module
public import Proofs.MvPolynomial.MvpolyMatrixDet32
public import Proofs.Matrix.MatrixDetComplexEq19

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g : ℕ}

private theorem matrix_complex_lem_41 : AuxNs1421 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

private theorem eq_of_matrix_complex_lem_26 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 1 τ = τ := by
  have h₁ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h₂ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h₃ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h₄ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, h₁, h₂, h₃, h₄]

private theorem of_matrix_complex_lem_62 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hτ : matrixComplexSumDef_13 c τ) : AuxNs1421 τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · rw [star_trivial]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hsum : 0 < ∑ i, (τ i i).im * x i ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc.le.trans (hτ.1 i)) (sq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (hc.trans_le (hτ.1 j)) (by positivity)⟩
    exact lt_of_lt_of_le (mul_pos hc hsum) (hτ.2.2.1 x)

private theorem compact_le_lem_4 {c : ℝ} (R : ℝ) (hc : 0 < c) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ matrixComplexSumDef_13 c τ ∧ ∑ j, (τ j j).im ≤ R} := by
  have aux_sym_903 : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) : Set (Matrix (Fin g) (Fin g) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine aux_sym_903.of_isClosed_subset ?_ ?_
  · have he : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j :=
      fun i j => continuous_id.matrix_elem i j
    have hY : Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ.map Complex.im :=
      continuous_id.matrix_map Complex.continuous_im
    simp only [matrixComplexSumDef_13, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (((isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        ((Complex.continuous_im.comp (he i i)).min (Complex.continuous_im.comp (he j j)))).inter
      ((isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (he i i)).mul continuous_const))
        (continuous_const.dotProduct (hY.matrix_mulVec continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const)))).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => Complex.continuous_im.comp (he j j))
        continuous_const))
  · rintro τ ⟨-, hτ, hR⟩
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    intro i j
    have hii : (τ i i).im ≤ R := by
      refine le_trans ?_ hR
      exact Finset.single_le_sum (f := fun j => (τ j j).im)
        (fun j _ => hc.le.trans (hτ.1 j)) (Finset.mem_univ i)
    have aux_sym_6739 : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans hii
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := add_le_add (hτ.2.2.2 i j) aux_sym_6739

theorem aux_lem_6450 : matrixDetComplexDef_19 := by
  intro g c a ι _ _ F hc ha h_step_23599 hcont h_step_3546 h_step_23750
  set s : ι → Matrix (Fin g) (Fin g) ℂ → ℝ :=
    fun i τ => ‖F i τ‖ * (τ.map Complex.im).det ^ a with h_step_18713
  have hnn : ∀ i τ, AuxNs1421 τ → 0 ≤ s i τ := fun i τ hτ =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.2.det_pos.le a)
  have h_step_11660 : ∀ j τ, AuxNs1421 τ →
      ∃ k τ', AuxNs1421 τ' ∧ matrixComplexSumDef_13 c τ' ∧ s j τ = s k τ' := by
    intro j τ hτ
    obtain ⟨γ, hγ, h_step_15608⟩ := h_step_23599 τ hτ
    obtain ⟨-, h_step_7331, hmul⟩ := aux_lem_33507 g γ hγ τ hτ
    let h_step_7962 : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
    have hinv : ((h_step_7962⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
        ∈ symplecticGroup (Fin g) ℤ := (h_step_7962⁻¹).2
    obtain ⟨k, hk⟩ := h_step_3546 _ hinv j
    refine ⟨k, _, h_step_7331, h_step_15608, ?_⟩
    have h1 : matrixComplexDef_22 ((h_step_7962⁻¹ : symplecticGroup (Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (matrixComplexDef_22 γ τ) = τ := by
      rw [← hmul _ hinv]
      have h2 : ((h_step_7962⁻¹ : symplecticGroup (Fin g) ℤ) :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
        congrArg Subtype.val (inv_mul_cancel h_step_7962)
      rw [h2, eq_of_matrix_complex_lem_26]
    have h3 := hk _ h_step_7331
    rw [h1] at h3
    exact h3
  obtain ⟨τr, h_step_39992⟩ : ∃ τ, AuxNs1421 τ ∧ matrixComplexSumDef_13 c τ := by
    obtain ⟨γ, hγ, h_step_15608⟩ := h_step_23599 _ matrix_complex_lem_41
    exact ⟨_, (aux_lem_33507 g γ hγ _ matrix_complex_lem_41).2.1, h_step_15608⟩
  suffices H : ∃ i τ₀, AuxNs1421 τ₀ ∧ matrixComplexSumDef_13 c τ₀ ∧
      ∀ j τ, AuxNs1421 τ → matrixComplexSumDef_13 c τ → s j τ ≤ s i τ₀ by
    obtain ⟨i, τ₀, h0, h_step_23048, hmax⟩ := H
    refine ⟨i, τ₀, h0, h_step_23048, fun j τ hτ => ?_⟩
    obtain ⟨k, τ', h', h'r, he⟩ := h_step_11660 j τ hτ
    show s j τ ≤ s i τ₀
    rw [he]
    exact hmax k τ' h' h'r
  by_cases hpos : ∃ i τ, AuxNs1421 τ ∧ matrixComplexSumDef_13 c τ ∧ 0 < s i τ
  swap
  · push Not at hpos
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, τr, h_step_39992.1, h_step_39992.2, fun j τ hτ h_step_29081 =>
      (hpos j τ hτ h_step_29081).trans (hnn i₀ τr h_step_39992.1)⟩
  obtain ⟨i₁, τ₁, h₁, h_step_20310, h_step_33418⟩ := hpos
  obtain ⟨R, hR⟩ := h_step_23750 (s i₁ τ₁ / 2) (by positivity)
  have hK := compact_le_lem_4 (g := g) R hc
  set K := {τ : Matrix (Fin g) (Fin g) ℂ |
    τ.IsSymm ∧ matrixComplexSumDef_13 c τ ∧ ∑ j, (τ j j).im ≤ R} with h_step_19517
  have hKs : K ⊆ {τ | AuxNs1421 τ} := fun τ hτ => of_matrix_complex_lem_62 hc hτ.1 hτ.2.1
  have h_step_15095 : τ₁ ∈ K := by
    refine ⟨h₁.1, h_step_20310, ?_⟩
    by_contra h
    push Not at h
    have := hR i₁ τ₁ h₁ h_step_20310 h.le
    linarith
  have h_step_55753 : ∀ i, ContinuousOn (s i) K := fun i =>
    ((hcont i).mono hKs).norm.mul ((Real.continuous_rpow_const ha).comp
      (continuous_id.matrix_map Complex.continuous_im).matrix_det).continuousOn
  choose h_step_29021 h_step_43447 h_step_27963 using fun i => hK.exists_isMaxOn ⟨τ₁, h_step_15095⟩ (h_step_55753 i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => s i (h_step_29021 i)
  refine ⟨i, h_step_29021 i, hKs (h_step_43447 i), (h_step_43447 i).2.1, fun j τ hτ h_step_29081 => ?_⟩
  by_cases ht : R ≤ ∑ j, (τ j j).im
  · have h4 := hR j τ hτ h_step_29081 ht
    have h5 : s i₁ τ₁ ≤ s i₁ (h_step_29021 i₁) := isMaxOn_iff.mp (h_step_27963 i₁) τ₁ h_step_15095
    have aux_sym_10106 := hi i₁
    linarith
  · push Not at ht
    exact (isMaxOn_iff.mp (h_step_27963 j) τ ⟨hτ.1, h_step_29081, ht.le⟩).trans (hi j)

end aux_sym_5167.aux_sym_6953
