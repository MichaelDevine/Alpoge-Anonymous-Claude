module

public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred196
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart11

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private lemma matrix_exists_lem_28 {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, CoreArithmeticNs3394 L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with h_step_hyp_26672
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have h_mem_hyp_3572 : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have witt_subspace_eq_zero_lem_174 : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, h_mem_hyp_3572, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun witt_subspace_eq_zero_lem_174 i) j
    simp only [h_step_hyp_26672, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma matrix_linear_prop_of_matrix_lem_148 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : IsMatrixAbsSumLePred c τ) : Siegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma compact_matrix_abs_le_lem_2 {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsMatrixAbsSumLePred c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have h_step_hyp_1538 : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have polynomial_rings_eq_lem_148 : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsMatrixAbsSumLePred c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [IsMatrixAbsSumLePred, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (h_step_hyp_1538 i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (h_step_hyp_1538 i j)).abs)
        ((Complex.continuous_im.comp (h_step_hyp_1538 i i)).min (Complex.continuous_im.comp (h_step_hyp_1538 j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (h_step_hyp_1538 i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (h_step_hyp_1538 i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (h_step_hyp_1538 i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset polynomial_rings_eq_lem_148 ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, matrix_linear_mem_lem_1702⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (matrix_linear_mem_lem_1702.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have core_arithmetic_eq_of_has_deriv_lem : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) core_arithmetic_eq_of_has_deriv_lem)


private lemma cont_matrix_abs_prop_lem_2 {g : ℕ} (hA : IsMatrixDetMemPred8)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (matrixMatrixDef_50 γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro τ hτ
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixMatrixDef_46 γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (matrixMatrixDef_42 γ) := by
    unfold matrixMatrixDef_42
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (matrixMatrixDef_46 γ) := by
    unfold matrixMatrixDef_46
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (matrixMatrixDef_46 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (matrixMatrixDef_46 γ τ).det := by
      have := NormedRing.inverse_continuousAt diff_det_eq_of_matrix_lem_6.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (matrixMatrixDef_50 γ) τ := by
    unfold matrixMatrixDef_50
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma norm_le_of_cont_compact_lem {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (coeff_ne_zero_of_val_lem : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, artin_galois_exists_of_submodule_matrix_lem⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (coeff_ne_zero_of_val_lem x₀ hx₀), fun x hx => artin_galois_exists_of_submodule_matrix_lem hx⟩

private lemma prod_mem_lem_22 {g M : ℕ} (x : CoreArithmeticNs3768 g M → ℂ)
    (T : Finset (CoreArithmeticNs3768 g M)) : eval x (mvpolyPolyProdDef_52 T) = ∏ c ∈ T, x c := by
  simp [mvpolyPolyProdDef_52]

private lemma matrix_linear_prop_of_matrix_exp_lem {g M : ℕ} (hA : IsMatrixDetMemPred8)
    (h_le_hyp_5486 : IsMatrixDetExistsPred50) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (h_exists_hyp_268 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : CoreArithmeticNs3768 g M → ℂ} {T : Finset (CoreArithmeticNs3768 g M)}
    (hT : IsMvpolyPolyAbsLtPred M T) (core_arithmetic_eq_lem_15176 : eval v (mvpolyPolyProdDef_52 T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), Siegel τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → IsMatrixAbsSumLePred c (matrixMatrixDef_50 γ τ') →
      s • matrixDef_484 M τ' ∈ O → ∑ i, ((matrixMatrixDef_50 γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [prod_mem_lem_22] at core_arithmetic_eq_lem_15176
  have h_step_hyp_32214 : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 core_arithmetic_eq_lem_15176
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with h_step_hyp_62146
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [h_step_hyp_62146, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ h_step_hyp_26672 hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have h_eq_hyp_1326 : η * ‖matrixDef_484 M τ'‖ ^ n < ∏ c ∈ T, ‖matrixDef_484 M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖matrixDef_484 M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖matrixDef_484 M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖matrixDef_484 M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖matrixDef_484 M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, h_step_hyp_41560, sumDef_264⟩ := h_le_hyp_5486 g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := sumDef_264 τ' hτ'
    have h_ne_zero_hyp_2022 : ∀ c, matrixDef_484 M (matrixMatrixDef_50 γ τ') (π c) =
        s₀ * ζ c * matrixDef_484 M τ' c := by
      intro c
      have := hθ 0 c
      simpa [matrixDef_484, matrixDef_668, mulVec_zero] using this
    have h_norm_hyp_56 : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖matrixDef_484 M (matrixMatrixDef_50 γ τ') (π c)‖ =
        ‖s₀‖ * ‖matrixDef_484 M τ' c‖ := by
      intro c; rw [h_ne_zero_hyp_2022, norm_mul, norm_mul, h_norm_hyp_56, mul_one]
    have h_le_hyp_1992 := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, h_step_hyp_4086⟩ := h_exists_hyp_268 _ h_le_hyp_1992 h_step_hyp_26672
    have hχ' := h_step_hyp_4086 _ (h_step_hyp_41560 T hT)
    rw [prod_mem_lem_22, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have h_le_hyp_10266 : δ ≤ ‖s₀‖ * ‖matrixDef_484 M τ'‖ := by
      have h1 : ‖matrixDef_668 M (matrixMatrixDef_50 γ τ') c'‖ =
          ‖s₀‖ * ‖matrixDef_484 M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have h_le_hyp_3512 : δ ^ n ≤ (‖s₀‖ * ‖matrixDef_484 M τ'‖) ^ n := pow_le_pow_left₀ hδ.le h_le_hyp_10266 n
    have h_norm_lt_hyp_36 : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((matrixMatrixDef_50 γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖matrixDef_484 M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h_le_hyp_3512 hη.le
        _ = ‖s₀‖ ^ n * (η * ‖matrixDef_484 M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖matrixDef_484 M τ' c‖ := mul_lt_mul_of_pos_left h_eq_hyp_1326 h_norm_lt_hyp_36
        _ ≤ _ := hχ'
    have h_lt_hyp_366 : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((matrixMatrixDef_50 γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((matrixMatrixDef_50 γ τ') i i).im)) := by
      rw [div_lt_iff₀ h_lt_hyp_366]; linarith
    have diff_on_diff_exists_lem_8 := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def matrixLinearDef_1046 {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : CoreArithmeticNs3768 g M) :
    CoreArithmeticNs3768 g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma matrix_linear_eq_of_matrix_lem_764 {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 (M * K) τ z (matrixLinearDef_1046 K hK c) = matrixDef_362 M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [matrixDef_362, matrixLinearDef_1046, key]

private lemma matrix_linear_prop_lem_1700 {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : CoreArithmeticNs3768 g M) :
    IsMatrixLinearDvdPred2 (M * K) M (matrixLinearDef_1046 K hK c) (matrixLinearDef_1046 K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [matrixLinearDef_1046]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma matrix_linear_ne_zero_of_matrix_lem_6 {g M : ℕ}
    (h_step_hyp_4916 : IsMatrixExistsPred84) (hA : IsMatrixDetMemPred8)
    (h_step_hyp_28710 : IsMatrixNeZeroPred4) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, CoreArithmeticNs3394 L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          matrixMatrixDef_128 M (matrixMatrixDef_50 δ τ) (A *ᵥ z) =
            μ • matrixMatrixDef_128 M τ z := by
  have h_le_hyp_5892 : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := h_step_hyp_4916 g M h_le_hyp_5892
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, h_step_hyp_10716, h_card_le_hyp_362⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := h_card_le_hyp_362 τ hτ
  let c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have abelianHeightsDef_556 : matrixMatrixDef_128 M (matrixMatrixDef_50 δ τ) (A *ᵥ z) =
      (h z * ε (matrixLinearDef_1046 K hK c₀)) • matrixMatrixDef_128 M τ z := by
    funext c
    simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
    rw [← matrix_linear_eq_of_matrix_lem_764 hK, ← matrix_linear_eq_of_matrix_lem_764 hK τ z c,
      h_step_hyp_10716 (matrixLinearDef_1046 K hK c₀) (matrixLinearDef_1046 K hK c)
        (matrix_linear_prop_lem_1700 hM hK c₀ c)]
    exact hθ z (matrixLinearDef_1046 K hK c)
  refine ⟨h z * ε (matrixLinearDef_1046 K hK c₀), fun h0 => ?_, abelianHeightsDef_556⟩
  apply h_step_hyp_28710 g M (matrixMatrixDef_50 δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [abelianHeightsDef_556, h0, zero_smul]

private lemma matrix_linear_eq_of_matrix_lem_1324 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with h_step_hyp_54166
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with h_step_hyp_44200
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [h_step_hyp_44200, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [h_step_hyp_54166, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma matrix_linear_ne_zero_of_matrix_lem_24 {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ matrixMatrixDef_128 M τ z =
        μ • matrixMatrixDef_128 M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := matrix_linear_eq_of_matrix_lem_1324 hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have prod_prop_lem : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + matrixMatrixDef_236 τ P Q := by
    rw [hz]
    funext i
    simp only [hw, matrixMatrixDef_236, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => prod_prop_lem _, fun j => prod_prop_lem _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
  rw [hzw, core_arithmetic_eq_lem_23976 g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma norm_le_lem_438 {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (core_arithmetic_eq_lem_15176 : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma norm_le_of_matrix_lem_50 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • matrixDef_484 M τ‖ ≤ ‖matrixDef_34 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (matrixDef_34 M τ z s r) (Sum.inl c)

private lemma norm_le_of_matrix_lem_24 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • matrixMatrixDef_128 M τ z‖ ≤ ‖matrixDef_34 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (matrixDef_34 M τ z s r) (Sum.inr c)

theorem matrix_linear_prop_lem_2422 (h_step_hyp_40530 : IsContMatrixAbsEqPred)
    (h_step_hyp_4916 : IsMatrixExistsPred84) (h_step_hyp_28710 : IsMatrixNeZeroPred4) :
    IsCompactMatrixExistsPred := by
  have hA : IsMatrixDetMemPred8 := matrix_linear_eq_lem_14128
  have h_step_hyp_24732 : IsMatrixExistsPred182 := core_arithmetic_prop_lem_2044 matrix_linear_eq_lem_14128
    core_arithmetic_eq_lem_12620 abs_eq_lem_774 matrix_linear_eq_lem_6786
  intro g
  obtain ⟨c, hc, h_step_hyp_26672⟩ := h_step_hyp_24732 g
  obtain ⟨M₁, hM₁⟩ := polynomial_rings_eq_lem_2294 g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM log_height_le_lem_26 τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) log_height_le_lem_26
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have h_le_hyp_750 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM log_height_le_lem_26
    omega
  obtain ⟨C, δ, hδ, h_exists_hyp_268⟩ := hM₁ M h_le_hyp_750
  obtain ⟨T, hT, hχ⟩ := core_arithmetic_eq_lem_3090 g M hM h4 τ hτ
  obtain ⟨B, O₁, h_step_hyp_29690, hB⟩ :=
    matrix_linear_prop_of_matrix_exp_lem hA core_arithmetic_eq_lem_8582 h2 hM hδ h_exists_hyp_268 hT hχ
  obtain ⟨L, hL, h_mem_hyp_3948⟩ := matrix_linear_ne_zero_of_matrix_lem_6 (g := g) h_step_hyp_4916 hA h_step_hyp_28710 hM h2
  obtain ⟨R, h_step_hyp_30270, h_step_hyp_9592⟩ := matrix_exists_lem_28 (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ IsMatrixAbsSumLePred c σ ∧
    ∑ i, (σ i i).im ≤ B} with h_step_hyp_33008
  have h_eq_hyp_2056 : IsCompact S₀ := compact_matrix_abs_le_lem_2 hc B
  have h_mem_hyp_3842 : ∀ σ ∈ S₀, Siegel σ := fun σ hσ => matrix_linear_prop_of_matrix_lem_148 hc hσ.1 hσ.2.1
  set h_mem_hyp_1276 := ⋃ ρ ∈ R, matrixMatrixDef_50 ρ '' S₀ with h_step_hyp_49710
  have h_compact_hyp_22 : IsCompact h_mem_hyp_1276 := R.isCompact_biUnion fun ρ hρ =>
    h_eq_hyp_2056.image_of_continuousOn ((cont_matrix_abs_prop_lem_2 hA (h_step_hyp_30270 ρ hρ)).mono h_mem_hyp_3842)
  have h_mem_hyp_594 : ∀ σ ∈ h_mem_hyp_1276, Siegel σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, h_step_hyp_41162, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (h_step_hyp_30270 ρ hρ) σ₀ (h_mem_hyp_3842 σ₀ h_step_hyp_41162)).2.1
  set polynomialRingsDef_194 : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (h_mem_hyp_1276 ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with h_step_hyp_22664
  have h_le_hyp_13050 : IsCompact polynomialRingsDef_194 := by
    refine (h_compact_hyp_22.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have h_subset_hyp_136 : polynomialRingsDef_194 ⊆ {p | Siegel p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact h_mem_hyp_594 _ hq
  have zmodDef_48 : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      matrixDef_34 M p.1 p.2 1 1) {p | Siegel p.1} :=
    (h_step_hyp_40530 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      matrixDef_484 M p.1) polynomialRingsDef_194 :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (zmodDef_48.mono h_subset_hyp_136)).congr fun p _ => by funext c; simp [matrixDef_34]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      matrixMatrixDef_128 M p.1 p.2) polynomialRingsDef_194 :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (zmodDef_48.mono h_subset_hyp_136)).congr fun p _ => by funext c; simp [matrixDef_34, matrixMatrixDef_128]
  obtain ⟨m₁, hm₁, h_step_hyp_55900⟩ := norm_le_of_cont_compact_lem h_le_hyp_13050 hF₁ fun p hp =>
    h_step_hyp_28710 g M p.1 0 hM h2 (h_subset_hyp_136 hp)
  obtain ⟨m₂, hm₂, h_step_hyp_28344⟩ := norm_le_of_cont_compact_lem h_le_hyp_13050 hF₂ fun p hp =>
    h_step_hyp_28710 g M p.1 p.2 hM h2 (h_subset_hyp_136 hp)
  set p₀ := matrixDef_232 M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (polynomialRingsDef_194 ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (h_le_hyp_13050.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact h_subset_hyp_136 hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      h_step_hyp_29690
  · intro τ' z s r hτ' hx
    have h1 : s • matrixDef_484 M τ' ∈ O₁ := hx.1
    have hxn : ‖matrixDef_34 M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, h_step_hyp_46566, h_step_hyp_15698⟩ := h_step_hyp_26672 τ' hτ'
    have h_mem_hyp_868 := hB τ' s γ₀ hτ' h_step_hyp_46566 h_step_hyp_15698 h1
    have h_mem_hyp_3500 : matrixMatrixDef_50 γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ h_step_hyp_46566 τ' hτ').2.1.1, h_step_hyp_15698, h_mem_hyp_868⟩
    obtain ⟨ρ, h_le_hyp_13792, hcong⟩ := h_step_hyp_9592 γ₀ h_step_hyp_46566
    have h_mem_hyp_2848 : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (h_step_hyp_30270 ρ h_le_hyp_13792) h_step_hyp_46566
    have hact : matrixMatrixDef_50 (ρ * γ₀) τ' = matrixMatrixDef_50 ρ (matrixMatrixDef_50 γ₀ τ') :=
      (hA g γ₀ h_step_hyp_46566 τ' hτ').2.2 ρ (h_step_hyp_30270 ρ h_le_hyp_13792)
    have h_step_hyp_35776 : matrixMatrixDef_50 (ρ * γ₀) τ' ∈ h_mem_hyp_1276 := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, h_le_hyp_13792, _, h_mem_hyp_3500, rfl⟩
    obtain ⟨A, h_step_hyp_17798⟩ := h_mem_hyp_3948 (ρ * γ₀) h_mem_hyp_2848 hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, h_ne_zero_hyp_2022⟩ := h_step_hyp_17798 0
    obtain ⟨μ₁, hμ₁, h_step_hyp_55702⟩ := h_step_hyp_17798 z
    rw [mulVec_zero] at h_ne_zero_hyp_2022
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, prod_prop_lem⟩ := matrix_linear_ne_zero_of_matrix_lem_24 hM (h_mem_hyp_594 _ h_step_hyp_35776) (A *ᵥ z)
    set τ'' := matrixMatrixDef_50 (ρ * γ₀) τ' with h_step_hyp_51768
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ polynomialRingsDef_194 := ⟨(τ'', a, b), ⟨h_step_hyp_35776, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : matrixDef_34 M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = matrixDef_34 M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun h_ne_zero_hyp_2022 c
        simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul] at e
        simp only [matrixDef_34, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, matrixDef_484,
          matrixDef_668, e]
        field_simp
      · have e := congrFun h_step_hyp_55702 c
        have e' := congrFun prod_prop_lem c
        simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [matrixDef_34, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine norm_le_lem_438 hm₁ (h_step_hyp_55900 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact norm_le_of_matrix_lem_50 τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine norm_le_lem_438 hm₂ (h_step_hyp_28344 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact norm_le_of_matrix_lem_24 τ'' w _ _

end Arithmetic2.AbelianHeights
