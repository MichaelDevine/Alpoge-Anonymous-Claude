module

public import Proofs.CoreArithmetic.AbelianHeightsContMatrixAbs
public import Proofs.CoreArithmetic.AbelianHeightsMatrix738
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearMatrixPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private def matrixDef_752 (M : ℕ) (a : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * a j)) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * a j) ⬝ᵥ w))

private theorem core_arithmetic_eq_of_matrix_lem_446 {M : ℕ} (hM : M ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ) (a b : Fin g → ℤ)
    (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 M τ (w + (M : ℂ) • matrixMatrixDef_236 τ a b) c =
      matrixDef_752 M a τ w * matrixDef_362 M τ w c := by
  have hcast : ∀ v : Fin g → ℤ, (fun j => (((M • v) j : ℤ) : ℂ)) = fun j => (M : ℂ) * v j := by
    intro v
    ext j
    simp
  have hl : (M : ℂ) • matrixMatrixDef_236 τ a b = matrixMatrixDef_236 τ (M • a) (M • b) := by
    simp only [matrixMatrixDef_236, hcast]
    ext j
    simp [mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hl, core_arithmetic_eq_lem_23976 g M τ w _ _ c hτ, matrixDef_752, hcast a, hcast b]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (((c.1 j : ℕ) : ℤ) * b j - a j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_mul, ← sub_eq_zero]
  have e₁ : ∑ j, (M : ℂ) * a j * (w j + ((c.2 j : ℕ) : ℂ) / M) =
      ∑ j, (M : ℂ) * a j * w j + ∑ j, (a j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₂ : ∑ j, ((c.1 j : ℕ) : ℂ) / M * ((M : ℂ) * b j) = ∑ j, ((c.1 j : ℕ) : ℂ) * b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e₁, e₂]
  simp only [Finset.sum_sub_distrib, sub_mul]
  have s₁ : ∑ x, (Real.pi : ℂ) * I * ((c.1 x : ℕ) : ℂ) * (b x : ℂ) * 2 =
      (Real.pi * I * ∑ x, ((c.1 x : ℕ) : ℂ) * (b x : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have s₂ : ∑ x, (Real.pi : ℂ) * I * (a x : ℂ) * ((c.2 x : ℕ) : ℂ) * 2 =
      (Real.pi * I * ∑ x, (a x : ℂ) * ((c.2 x : ℕ) : ℂ)) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf
  ring_nf at s₁ s₂
  linear_combination -s₁ + s₂

private theorem cont_prop_of_matrix_lem_10 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ContinuousAt (matrixMatrixDef_20 γ) τ := by
  have hden : Continuous (matrixMatrixDef_60 γ) :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixMatrixDef_60 γ τ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (matrix_linear_eq_lem_12644 g γ τ hγ hτ).1
  show ContinuousAt (fun σ => ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ +
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (matrixMatrixDef_60 γ σ)⁻¹) τ
  exact ((continuous_const.matrix_mul continuous_id).add continuous_const).continuousAt.mul
    (hinv.comp hden.continuousAt)

private theorem matrix_eq_of_cont_lem_4 (M : ℕ) (a : Fin g → ℤ) :
    Continuous fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      matrixDef_752 M a x.1 x.2 := by
  unfold matrixDef_752
  exact continuous_exp.comp ((continuous_const.mul (continuous_const.dotProduct
    (continuous_fst.matrix_mulVec continuous_const))).neg.sub
    (continuous_const.mul (continuous_const.dotProduct continuous_snd)))

theorem core_arithmetic_eq_lem_18968 : IsCoreArithmeticEqPred1958 := by
  intro hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 hX hC g
  obtain ⟨K, hK, h_mem_hyp_1704⟩ := matrix_mem_lem_228 hB hE h_step_hyp_58680 h_step_hyp_9386 h_step_hyp_49488 hInj matrix_eq_zero_lem_168 g
  obtain ⟨K₂, hK₂, hT⟩ := hX g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM log_height_le_lem_26 τ z₀ hτ hz₀ p hp hfp ε hε => ?_⟩
  obtain ⟨h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r⟩ := p
  change Siegel h_matrix_hyp_54 at hp
  have h_ne_hyp_404 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ log_height_le_lem_26
  have hKM : 2 * K ∣ M := dvd_trans ⟨K₂, rfl⟩ log_height_le_lem_26
  have h_dvd_hyp_64 : K₂ ∣ M := dvd_trans ⟨2 * K, by ring⟩ log_height_le_lem_26
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h_ne_hyp_404
  have prop_fld_1538 : M ≠ 0 := hM.ne'
  have h_eq_hyp_6100 : ∀ c, s * matrixDef_362 M h_matrix_hyp_54 0 c = matrixDef_362 M τ 0 c := fun c => by
    have := congrFun hfp (Sum.inl c)
    simpa [matrixDef_34, matrixDef_232, matrixDef_484, matrixDef_668] using this
  have h_mem_hyp_2252 : ∀ c, r * matrixDef_362 M h_matrix_hyp_54 IsSchemesCurvesNeZeroPred10 c = matrixDef_362 M τ z₀ c := fun c => by
    have := congrFun hfp (Sum.inr c)
    simpa [matrixDef_34, matrixDef_232] using this
  let c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨c₁, -, hc₁⟩ := hC g 2 M τ c₀ le_rfl hM h_ne_hyp_404 hτ
  have hs : s ≠ 0 := by
    rintro rfl
    apply hc₁
    simp only [matrixDef_668]
    rw [← h_eq_hyp_6100 c₁, zero_mul]
  obtain ⟨c₂, hc₂⟩ := hz₀
  have hr : r ≠ 0 := by
    rintro rfl
    apply hc₂
    rw [← h_mem_hyp_2252 c₂, zero_mul]
  obtain ⟨γ, hγ, hcong, h_step_hyp_19646⟩ := h_mem_hyp_1704 M hM hKM h_matrix_hyp_54 τ hp hτ
    ⟨s, hs, funext fun c => by
      simp only [Pi.smul_apply, smul_eq_mul, matrixDef_668]
      rw [h_eq_hyp_6100 c]⟩
  obtain ⟨h_mem_hyp_382, A, h, h_step_hyp_10716, hA, hh, hθ⟩ := hT M hM h_dvd_hyp_64 h_ne_hyp_404 γ hγ hcong
  have h_step_hyp_39132 : ∀ τ', Siegel τ' → ∀ z, h (τ', z) ≠ 0 := fun τ' h' z => (hθ τ' h' z).1
  obtain ⟨e, he⟩ : ∃ e, e = s / h (h_matrix_hyp_54, 0) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := he ▸ div_ne_zero hs (h_step_hyp_39132 h_matrix_hyp_54 hp 0)
  have key : ∀ c, h_mem_hyp_382 c = e := by
    intro c
    obtain ⟨c', h_step_hyp_50286, coeff_ne_zero_of_val_lem⟩ := hC g 2 M h_matrix_hyp_54 c le_rfl hM h_ne_hyp_404 hp
    rw [h_step_hyp_10716 c c' h_step_hyp_50286, he, eq_div_iff (h_step_hyp_39132 h_matrix_hyp_54 hp 0)]
    simp only [matrixDef_668] at coeff_ne_zero_of_val_lem
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    have := (hθ h_matrix_hyp_54 hp 0).2 c'
    rw [mulVec_zero, ← h_step_hyp_19646] at this
    rw [h_eq_hyp_6100 c', this]
    ring
  have hθs : ∀ c, matrixDef_362 M τ (A h_matrix_hyp_54 *ᵥ IsSchemesCurvesNeZeroPred10) c =
      h (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10) * e / r * matrixDef_362 M τ z₀ c := by
    intro c
    have := (hθ h_matrix_hyp_54 hp IsSchemesCurvesNeZeroPred10).2 c
    rw [← h_step_hyp_19646, key c] at this
    rw [this, ← h_mem_hyp_2252 c]
    field_simp
  obtain ⟨a, b, hab⟩ := hInj g M τ z₀ (A h_matrix_hyp_54 *ᵥ IsSchemesCurvesNeZeroPred10) hM2 hτ
    ⟨h (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10) * e / r, div_ne_zero (mul_ne_zero (h_step_hyp_39132 h_matrix_hyp_54 hp IsSchemesCurvesNeZeroPred10) he0) hr,
      funext fun c => by
        simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
        exact hθs c⟩
  have h_step_hyp_19782 : matrixDef_752 M a τ z₀ = h (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10) * e / r := by
    have h₁ := hθs c₂
    rw [hab, core_arithmetic_eq_of_matrix_lem_446 prop_fld_1538 hτ.1] at h₁
    exact mul_right_cancel₀ hc₂ h₁
  obtain ⟨h_step_hyp_26694, hfτ⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ →
      Matrix (Fin g) (Fin g) ℂ, f = fun q => matrixMatrixDef_20 γ q.1 := ⟨_, rfl⟩
  obtain ⟨abelianHeightsDef_16, hfz⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      f = fun q => A q.1 *ᵥ q.2.1 - (M : ℂ) • matrixMatrixDef_236 (h_step_hyp_26694 q) a b := ⟨_, rfl⟩
  obtain ⟨fs, matrix_eq_lem_1888⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.1 / (h (q.1, 0) * e) := ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ,
      f = fun q => q.2.2.2 * matrixDef_752 M a (h_step_hyp_26694 q) (abelianHeightsDef_16 q) / (h (q.1, q.2.1) * e) :=
    ⟨_, rfl⟩
  set S : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) := {q | Siegel q.1} with h_step_hyp_43226
  have hpS : (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) ∈ S := hp
  have h_step_hyp_11310 : h_step_hyp_26694 (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) = τ := by rw [hfτ, h_step_hyp_19646]
  have coeffDef_70 : abelianHeightsDef_16 (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) = z₀ := by
    rw [hfz]
    simp only
    rw [hfτ]
    simp only
    rw [← h_step_hyp_19646, hab, add_sub_cancel_right]
  have core_arithmetic_eq_lem_9548 : fs (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) = 1 := by
    rw [matrix_eq_lem_1888]
    simp only
    rw [he]
    field_simp [h_step_hyp_39132 h_matrix_hyp_54 hp 0]
  have vr : fr (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) = 1 := by
    rw [hfr]
    simp only
    rw [h_step_hyp_11310, coeffDef_70, h_step_hyp_19782]
    field_simp [h_step_hyp_39132 h_matrix_hyp_54 hp IsSchemesCurvesNeZeroPred10]
  have val_exists_lem_152 : ContinuousWithinAt h_step_hyp_26694 S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) := by
    rw [hfτ]
    exact (ContinuousAt.comp (f := Prod.fst) (x := (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r)) (cont_prop_of_matrix_lem_10 hγ hp)
      continuous_fst.continuousAt).continuousWithinAt
  have coreArithmeticDef_2748 : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      A q.1) S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) :=
    (hA h_matrix_hyp_54 hp).comp continuous_fst.continuousWithinAt fun q hq => hq
  have submoduleDef_248 : ContinuousWithinAt abelianHeightsDef_16 S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) := by
    rw [hfz]
    have hmul : ContinuousWithinAt (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
        A q.1 *ᵥ q.2.1) S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) :=
      (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
        (coreArithmeticDef_2748.prodMk continuous_snd.fst.continuousWithinAt)
    have h_step_hyp_7594 : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ => matrixMatrixDef_236 σ a b :=
      (continuous_id.matrix_mulVec continuous_const).add continuous_const
    have h_cont_hyp_252 : ContinuousWithinAt (fun q => matrixMatrixDef_236 (h_step_hyp_26694 q) a b) S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) :=
      h_step_hyp_7594.continuousAt.comp_continuousWithinAt val_exists_lem_152
    exact hmul.sub (h_cont_hyp_252.const_smul (M : ℂ))
  have ch : ∀ w : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → Fin g → ℂ,
      ContinuousWithinAt w S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) →
      ContinuousWithinAt (fun q => h (q.1, w q)) S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) := fun w hw =>
    ContinuousWithinAt.comp
      (f := fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (q.1, w q))
      (x := (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r))
      (hh (h_matrix_hyp_54, w (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r)) hp) (continuous_fst.continuousWithinAt.prodMk hw) fun q hq => hq
  have cs : ContinuousWithinAt fs S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) := by
    rw [matrix_eq_lem_1888]
    exact continuous_snd.snd.fst.continuousWithinAt.div
      ((ch (fun _ => 0) continuousWithinAt_const).mul continuousWithinAt_const)
      (mul_ne_zero (h_step_hyp_39132 h_matrix_hyp_54 hp 0) he0)
  have cr : ContinuousWithinAt fr S (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r) := by
    rw [hfr]
    exact (continuous_snd.snd.snd.continuousWithinAt.mul
      ((matrix_eq_of_cont_lem_4 M a).continuousAt.comp_continuousWithinAt
        (val_exists_lem_152.prodMk submoduleDef_248))).div
      ((ch (fun q => q.2.1) continuous_snd.fst.continuousWithinAt).mul continuousWithinAt_const)
      (mul_ne_zero (h_step_hyp_39132 h_matrix_hyp_54 hp IsSchemesCurvesNeZeroPred10) he0)
  have hball : ∀ {x y : ℂ} {f : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ → ℂ},
      Tendsto f (𝓝[S] (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r)) (𝓝 y) → y = x →
      ∀ᶠ q in 𝓝[S] (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r), ‖f q - x‖ < ε := by
    intro x y f hf hy
    subst hy
    exact (hf.eventually (Metric.ball_mem_nhds _ hε)).mono fun q hq => by
      rwa [dist_eq_norm] at hq
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ q in 𝓝[S] (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r), (∀ i j, ‖h_step_hyp_26694 q i j - τ i j‖ < ε) ∧
      (∀ j, ‖abelianHeightsDef_16 q j - z₀ j‖ < ε) ∧ ‖fs q - 1‖ < ε ∧ ‖fr q - 1‖ < ε := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((eventually_all.2 fun j => ?_).and ((hball cs core_arithmetic_eq_lem_9548).and (hball cr vr)))
    · have t₁ : Tendsto h_step_hyp_26694 (𝓝[S] (h_matrix_hyp_54, IsSchemesCurvesNeZeroPred10, s, r)) (𝓝 τ) := h_step_hyp_11310 ▸ val_exists_lem_152.tendsto
      exact hball (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t₁ i) j) rfl
    · exact hball ((continuous_apply j).continuousAt.tendsto.comp submoduleDef_248) (by rw [coeffDef_70])
  rw [eventually_nhdsWithin_iff] at matrix_linear_eq_of_mvpoly_poly_lem_12
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with q hq h_mem_hyp_2486
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq h_mem_hyp_2486
  have hsq := matrix_linear_eq_lem_12644 g γ q.1 hγ h_mem_hyp_2486
  have h_step_hyp_35594 : h_step_hyp_26694 q = matrixMatrixDef_20 γ q.1 := by rw [hfτ]
  refine ⟨h_step_hyp_26694 q, abelianHeightsDef_16 q, fs q, fr q, h_step_hyp_35594 ▸ hsq.2, ?_, h₁, h₂, h₃, h₄⟩
  funext x
  rcases x with c | c
  · have hc := (hθ q.1 h_mem_hyp_2486 0).2 c
    rw [mulVec_zero, key c] at hc
    simp only [matrixDef_34, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, matrixDef_484,
      matrixDef_668]
    rw [h_step_hyp_35594, hc, matrix_eq_lem_1888]
    field_simp [h_step_hyp_39132 q.1 h_mem_hyp_2486 0]
  · have hc := (hθ q.1 h_mem_hyp_2486 q.2.1).2 c
    rw [key c] at hc
    have hshift : A q.1 *ᵥ q.2.1 = abelianHeightsDef_16 q + (M : ℂ) • matrixMatrixDef_236 (h_step_hyp_26694 q) a b := by
      rw [hfz]
      simp only
      rw [sub_add_cancel]
    rw [hshift, ← h_step_hyp_35594, core_arithmetic_eq_of_matrix_lem_446 prop_fld_1538 (h_step_hyp_35594 ▸ hsq.2).1] at hc
    simp only [matrixDef_34, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    calc fr q * matrixDef_362 M (h_step_hyp_26694 q) (abelianHeightsDef_16 q) c
        = q.2.2.2 / (h (q.1, q.2.1) * e) *
            (matrixDef_752 M a (h_step_hyp_26694 q) (abelianHeightsDef_16 q) * matrixDef_362 M (h_step_hyp_26694 q) (abelianHeightsDef_16 q) c) := by
          rw [hfr]
          ring
      _ = q.2.2.2 / (h (q.1, q.2.1) * e) * (h (q.1, q.2.1) * e * matrixDef_362 M q.1 q.2.1 c) :=
          by rw [hc]
      _ = q.2.2.2 * matrixDef_362 M q.1 q.2.1 c := by
          field_simp [h_step_hyp_39132 q.1 h_mem_hyp_2486 q.2.1]

end Arithmetic2.AbelianHeights

