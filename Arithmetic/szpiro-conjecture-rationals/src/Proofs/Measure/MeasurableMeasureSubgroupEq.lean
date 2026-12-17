module
public import Proofs.Weierstrass.WeierstrassPrimeComplex2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold ENNReal
open ModularForm

private lemma complex_eq_lem_123 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 M) : (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  rw [SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

private lemma aux_mem_lem_621 {M : ℕ} {γ : SL(2, ℤ)}
    (h : γ ∈ CongruenceSubgroup.Gamma M) : γ ∈ Gamma0 M :=
  Gamma0_mem.mpr (Gamma_mem.mp h).2.2.1

private lemma complex_eq_lem_114 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (σ : SL(2, ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma M) :
    ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ∣[(2 : ℤ)] γ = (f : ℍ → ℂ) ∣[(2 : ℤ)] σ := by
  rw [← SlashAction.slash_mul]
  have : σ * γ = (σ * γ * σ⁻¹) * σ := by group
  rw [this, SlashAction.slash_mul, complex_eq_lem_123 f
    (aux_mem_lem_621 ((CongruenceSubgroup.Gamma_normal M).conj_mem _ hγ σ))]

private lemma complex_eq_lem_398 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (σ : SL(2, ℤ)) (τ : ℍ) :
    ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) ((M : ℝ) +ᵥ τ) = ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ := by
  let F : SlashInvariantForm (CongruenceSubgroup.Gamma M) 2 :=
    { toFun := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ
      slash_action_eq' := fun γ hγ => by
        obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.mp hγ
        exact complex_eq_lem_114 f σ hγ' }
  have h := SlashInvariantForm.vAdd_width_periodic M 2 1 F τ
  simpa [F] using h

private lemma complex_coeff_eq_zero_lem_2 {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (σ : SL(2, ℤ)) :
    (qExpansion M ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ)).coeff 0 = 0 ∧ ∀ τ : ℍ,
      HasSum (fun n : ℕ => (qExpansion M ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ)).coeff n *
        Function.Periodic.qParam M τ ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) := by
  have hh : (0 : ℝ) < M := by exact_mod_cast hM
  have hper := UpperHalfPlane.periodic_comp_ofComplex (complex_eq_lem_398 f σ)
  have h_step_52819 : MDiff ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) := by
    rw [SL_slash]
    exact (ModularFormClass.holo f).slash 2 _
  have : NeZero M := ⟨by omega⟩
  have hbdd := ModularFormClass.bdd_at_infty_slash f σ
  have aux_sym_6647 := CuspFormClass.zero_at_infty_slash f σ
  refine ⟨?_, fun τ => ?_⟩
  · simp [qExpansion_coeff, aux_sym_6647.cuspFunction_apply_zero hh]
  · simpa [smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion hh hper h_step_52819 hbdd τ

private lemma measurable_complex_lem_2 :
    MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have h : ((↑) : ℍ → ℂ) '' ModularGroup.fd =
      {z : ℂ | 0 < z.im} ∩ {z | 1 ≤ Complex.normSq z} ∩ {z | |z.re| ≤ 1 / 2} := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨⟨τ.im_pos, hτ.1⟩, hτ.2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩
      exact ⟨⟨z, h0⟩, ⟨h1, h2⟩, rfl⟩
  rw [h]
  exact ((isOpen_lt continuous_const Complex.continuous_im).measurableSet.inter
    (isClosed_le continuous_const Complex.continuous_normSq).measurableSet).inter
    (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).measurableSet

private lemma complex_ennreal_le_lem_2 {M : ℕ} (h_step_14236 : AuxNs2166) (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (γ : SL(2, ℤ)) :
    aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) ModularGroup.fd ≤ ENNReal.ofReal (integralComplexNormDef_2 f) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 M) γ⁻¹
  have h_step_14951 : (f : ℍ → ℂ) ∣[(2 : ℤ)] ((QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M).out)⁻¹ =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ := by
    rw [hh, mul_inv_rev, inv_inv, SlashAction.slash_mul, complex_eq_lem_123 f (inv_mem h.2)]
  rw [(h_step_14236 M f hM).1, ← h_step_14951]
  exact ENNReal.le_tsum (f := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd) _

private lemma i_union_subset_lem (M : ℕ) :
    aux_sym_314 M 1 ⊆ ⋃ j : Fin (M + 1),
      (fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd := by
  intro τ hτ
  obtain ⟨h0, hM, h1⟩ := hτ
  have h_step_7483 : (⌊τ.re + 1 / 2⌋₊ : ℝ) ≤ τ.re + 1 / 2 := Nat.floor_le (by linarith)
  have h_step_10845 : τ.re + 1 / 2 < ⌊τ.re + 1 / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have h_step_27819 : ⌊τ.re + 1 / 2⌋₊ < M + 1 := by
    have : τ.re + 1 / 2 < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.floor_lt (by linarith)).mpr this
  refine Set.mem_iUnion.mpr ⟨⟨⌊τ.re + 1 / 2⌋₊, h_step_27819⟩,
    ModularGroup.T ^ (-(⌊τ.re + 1 / 2⌋₊ : ℤ)) • τ, ?_, ?_⟩
  · have aux_sym_8919 : (ModularGroup.T ^ (-(⌊τ.re + 1 / 2⌋₊ : ℤ)) • τ).re =
        τ.re - ⌊τ.re + 1 / 2⌋₊ := by
      rw [ModularGroup.re_T_zpow_smul]
      push_cast
      ring
    have aux_sym_6739 : (ModularGroup.T ^ (-(⌊τ.re + 1 / 2⌋₊ : ℤ)) • τ).im = τ.im :=
      ModularGroup.im_T_zpow_smul _ _
    refine ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, aux_sym_6739]
      nlinarith [mul_self_nonneg (ModularGroup.T ^ (-(⌊τ.re + 1 / 2⌋₊ : ℤ)) • τ).re]
    · rw [aux_sym_8919, abs_le]
      constructor <;> linarith
  · change ModularGroup.T ^ ((⌊τ.re + 1 / 2⌋₊ : ℕ) : ℤ) •
      ModularGroup.T ^ (-(⌊τ.re + 1 / 2⌋₊ : ℤ)) • τ = τ
    rw [smul_smul, ← zpow_add]
    simp

private lemma ennreal_le_lem_10 {M : ℕ} (h_step_47246 : measurableComplexDef) (h_step_14236 : AuxNs2166) (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2) (σ : SL(2, ℤ)) :
    aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (aux_sym_314 M 1) ≤
      ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (integralComplexNormDef_2 f) := by
  calc aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (aux_sym_314 M 1)
      ≤ aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (⋃ j : Fin (M + 1),
          (fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd) := by
        unfold aux_sym_6545
        exact lintegral_mono_set (Set.image_mono (i_union_subset_lem M))
    _ ≤ ∑ j : Fin (M + 1), aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ)
          ((fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd) := by
        unfold aux_sym_6545
        rw [Set.image_iUnion]
        refine (lintegral_iUnion_le _ _).trans ?_
        rw [tsum_fintype]
    _ ≤ ∑ _j : Fin (M + 1), ENNReal.ofReal (integralComplexNormDef_2 f) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← h_step_47246 _ _ _ measurable_complex_lem_2, ← SlashAction.slash_mul]
        exact complex_ennreal_le_lem_2 h_step_14236 hM f _
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (integralComplexNormDef_2 f) := by
        simp

private lemma norm_le_lem_12 {M S : ℝ} (hM : 0 < M) (hS : 0 ≤ S) {b : ℕ → ℂ} (aux_sym_989 : b 0 = 0)
    (h_step_12338 : ∀ n : ℕ, M ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * 1 / M) / (4 * π * n) ≤ S) (n : ℕ) :
    ‖b n‖ ≤ (4 * π * S / M ^ 2 + 1) * n * exp (2 * π * n / M) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aux_sym_989]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_4308 : 0 < exp (2 * π * n / M) := exp_pos _
  have aux_sym_4200 : exp (-4 * π * n * 1 / M) = (exp (2 * π * n / M) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hK0 : 0 ≤ 4 * π * S / M ^ 2 := by positivity
  have h1 := h_step_12338 n
  rw [aux_sym_4200, div_le_iff₀ (by positivity)] at h1
  have h2 : M ^ 2 * ‖b n‖ ^ 2 ≤ S * (4 * π * n) * exp (2 * π * n / M) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (exp (2 * π * n / M)))
    rwa [mul_assoc (M ^ 2 * ‖b n‖ ^ 2), inv_mul_cancel₀ (by positivity), mul_one] at this
  have h3 : ‖b n‖ ^ 2 ≤ 4 * π * S / M ^ 2 * n * exp (2 * π * n / M) ^ 2 := by
    rw [show 4 * π * S / M ^ 2 * n * exp (2 * π * n / M) ^ 2 =
      S * (4 * π * n) * exp (2 * π * n / M) ^ 2 / M ^ 2 by ring, le_div_iff₀ (by positivity)]
    linarith
  have h_step_48209 : 4 * π * S / M ^ 2 ≤ (4 * π * S / M ^ 2 + 1) ^ 2 := by nlinarith
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h4 : 4 * π * S / M ^ 2 * n ≤ (4 * π * S / M ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 :=
    mul_le_mul h_step_48209 hnn (by positivity) (by positivity)
  have h5 : 4 * π * S / M ^ 2 * n * exp (2 * π * n / M) ^ 2 ≤
      ((4 * π * S / M ^ 2 + 1) * n * exp (2 * π * n / M)) ^ 2 := by
    calc 4 * π * S / M ^ 2 * n * exp (2 * π * n / M) ^ 2
        ≤ (4 * π * S / M ^ 2 + 1) ^ 2 * (n : ℝ) ^ 2 * exp (2 * π * n / M) ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = ((4 * π * S / M ^ 2 + 1) * n * exp (2 * π * n / M)) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h3.trans h5)

private lemma norm_exp_le_of_complex_lem_15 {M A y : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hy : 2 ≤ y)
    {b : ℕ → ℂ} {q z : ℂ} (hq : ‖q‖ = exp (-2 * π * y / M))
    (hsum : HasSum (fun n : ℕ => b n * q ^ n) z)
    (hb : ∀ n : ℕ, ‖b n‖ ≤ A * n * exp (2 * π * n / M)) :
    ‖z‖ ≤ 4 * A * M ^ 2 * exp (-y / M) := by
  have aux_sym_7333 : 0 < M := by linarith
  have hu0 : 0 < 2 * π * (y - 1) / M := by
    have : 0 < y - 1 := by linarith
    positivity
  have hr0 : 0 ≤ exp (-(2 * π * (y - 1) / M)) := (exp_pos _).le
  have hr1 : exp (-(2 * π * (y - 1) / M)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have key : ∀ n : ℕ, exp (2 * π * n / M) * exp (-2 * π * y / M) ^ n =
      exp (-(2 * π * (y - 1) / M)) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h_step_12338 : ∀ n : ℕ, ‖b n * q ^ n‖ ≤ A * (n * exp (-(2 * π * (y - 1) / M)) ^ n) := by
    intro n
    rw [norm_mul, norm_pow, hq]
    calc ‖b n‖ * exp (-2 * π * y / M) ^ n
        ≤ A * n * exp (2 * π * n / M) * exp (-2 * π * y / M) ^ n :=
          mul_le_mul_of_nonneg_right (hb n) (by positivity)
      _ = A * (n * exp (-(2 * π * (y - 1) / M)) ^ n) := by
          rw [← key n]
          ring
  have h_step_54523 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg hr0] : ‖exp (-(2 * π * (y - 1) / M))‖ < 1)).mul_left A
  have hz := hsum.norm_le_of_bounded h_step_54523 h_step_12338
  set u := 2 * π * (y - 1) / M with hu
  set r := exp (-u) with hr
  have aux_sym_4200 : 1 + u ≤ exp u := by linarith [Real.add_one_le_exp u]
  have h_step_36076 : r * exp u = 1 := by
    rw [hr, ← Real.exp_add]
    simp
  have h_step_25400 : u * M = 2 * π * (y - 1) := by
    rw [hu]
    field_simp
  have ha : u ≤ (1 - r) * (1 + u) := by nlinarith
  have hb' : 1 + u ≤ 2 * M * u := by nlinarith [pi_gt_three]
  have h1r : 1 ≤ 2 * M * (1 - r) := by nlinarith
  have h1r2 : 0 < (1 - r) ^ 2 := by nlinarith
  have hsq : r / (1 - r) ^ 2 ≤ 4 * M ^ 2 * r := by
    rw [div_le_iff₀ h1r2]
    have h3 : 1 ≤ (2 * M * (1 - r)) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hr0]
  have h_step_52497 : r ≤ exp (-y / M) := by
    rw [hr, exp_le_exp, hu, neg_div, neg_le_neg_iff]
    exact (div_le_div_iff_of_pos_right aux_sym_7333).mpr (by nlinarith [pi_gt_three])
  calc ‖z‖ ≤ A * (r / (1 - r) ^ 2) := hz
    _ ≤ A * (4 * M ^ 2 * r) := mul_le_mul_of_nonneg_left hsq hA
    _ ≤ A * (4 * M ^ 2 * exp (-y / M)) := by gcongr
    _ = 4 * A * M ^ 2 * exp (-y / M) := by ring

theorem aux_lem_12477 : auxDef_10198 := by
  intro P h_step_55330 h_step_14236 h_step_47246 h_step_13558 M f a hM hf ha σ τ hτ
  set C₀ : ℝ := (P 0 : ℝ)
  have hC₁ : 0 ≤ C₀ := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨aux_sym_989, hsum⟩ := complex_coeff_eq_zero_lem_2 hM f σ
  have hP : integralComplexNormDef_2 f ≤ C₀ * (M : ℝ) ^ 2 := by
    have h := h_step_13558 0 M f a hM hf ha
    rw [show (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
    exact h
  have hS0 : 0 ≤ ((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2) := by positivity
  have h_step_42243 : aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (aux_sym_314 M 1) ≤
      ENNReal.ofReal (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) := by
    calc aux_sym_6545 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (aux_sym_314 M 1)
        ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (integralComplexNormDef_2 f) :=
          ennreal_le_lem_10 h_step_47246 h_step_14236 hM f σ
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C₀ * (M : ℝ) ^ 2) := by
          gcongr
      _ = ENNReal.ofReal (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) := by
          rw [show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by push_cast; ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg (M + 1)), ENNReal.ofReal_natCast]
  obtain ⟨h_step_44488, -⟩ := h_step_55330 ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) M 1
    (fun n => (qExpansion M ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ)).coeff n) aux_sym_7333 one_pos aux_sym_989 hsum
  have h_step_12338 : ∀ n : ℕ, (M : ℝ) ^ 2 * ‖(qExpansion M ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ)).coeff n‖ ^ 2 *
      exp (-4 * π * n * 1 / M) / (4 * π * n) ≤ ((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2) :=
    fun n => (ENNReal.ofReal_le_ofReal_iff hS0).mp
      ((ENNReal.le_tsum n).trans (h_step_44488.symm.le.trans h_step_42243))
  have hA : 0 ≤ 4 * π * (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) / (M : ℝ) ^ 2 + 1 := by
    positivity
  have hz := norm_exp_le_of_complex_lem_15 hM1 hA hτ (Function.Periodic.norm_qParam _ _) (hsum τ)
    (norm_le_lem_12 aux_sym_7333 hS0 aux_sym_989 h_step_12338)
  have h_step_32240 : 4 * π * (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) / (M : ℝ) ^ 2 + 1 ≤
      (8 * π * C₀ + 1) * M := by
    rw [show 4 * π * (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) / (M : ℝ) ^ 2 =
      4 * π * ((M : ℝ) + 1) * C₀ by field_simp]
    nlinarith [pi_pos, mul_nonneg pi_pos.le hC₁]
  have hconst : 4 * (8 * π * C₀ + 1) ≤ ((auxDef_5213 P : ℕ) : ℝ) := by
    rw [auxDef_5213]
    push_cast
    nlinarith [Real.pi_lt_d2, hC₁]
  calc ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖
      ≤ 4 * (4 * π * (((M : ℝ) + 1) * (C₀ * (M : ℝ) ^ 2)) / (M : ℝ) ^ 2 + 1) *
          (M : ℝ) ^ 2 * exp (-τ.im / M) := hz
    _ ≤ 4 * ((8 * π * C₀ + 1) * M) * (M : ℝ) ^ 2 * exp (-τ.im / M) := by gcongr
    _ = 4 * (8 * π * C₀ + 1) * (M : ℝ) ^ 3 * exp (-τ.im / M) := by ring
    _ ≤ ((auxDef_5213 P : ℕ) : ℝ) * (M : ℝ) ^ 3 * exp (-τ.im / M) := by gcongr

end AuxNs3019
