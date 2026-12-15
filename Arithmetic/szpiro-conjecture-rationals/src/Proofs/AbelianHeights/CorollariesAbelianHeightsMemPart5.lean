module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AbelianHeightsNs306

lemma abelian_heights_mem_lem_6 {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma abelian_heights_mem_lem_112 (N : ℕ) : matrixDetDef_74 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [matrixDetDef_74]

lemma abelian_heights_eq_lem_218 (N : ℕ) :
    matrixDetDef_74 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [matrixDetDef_74, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma abelian_heights_eq_lem_2414 (hE : ComplexAnalyticNs44) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : CoreArithmeticNs2810 f a) (τ : ℍ) :
    abelianHeightsDef_800 a (matrixDetDef_74 N • τ) = abelianHeightsDef_800 a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : matrixDetDef_74 N ∈ Gamma0 M := abelian_heights_mem_lem_6 hMN (abelian_heights_mem_lem_112 N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have core_arithmetic_eq_of_has_deriv_lem : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, core_arithmetic_eq_of_has_deriv_lem]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => abelianHeightsDef_800 a (matrixDetDef_74 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => abelianHeightsDef_800 a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, abelian_heights_eq_lem_218, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => abelianHeightsDef_800 a (matrixDetDef_74 N • ModularGroup.S • τ') -
      abelianHeightsDef_800 a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, abelianHeightsDef_800 a (matrixDetDef_74 N • ModularGroup.S • τ') -
      abelianHeightsDef_800 a (ModularGroup.S • τ') = abelianHeightsDef_800 a (matrixDetDef_74 N • τ) - abelianHeightsDef_800 a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma abs_le_lem_2236 (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma abs_eq_lem_58 (hE : ComplexAnalyticNs44) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : CoreArithmeticNs2810 f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | sumDef_622 a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, diff_deriv_eq_lem_12, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have witt_subspace_eq_zero_lem_174 : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := diff_deriv_eq_lem_12 1 τ
      have hc : (fun z : ℂ => abelianHeightsDef_800 a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (abs_le_lem_2236 _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [witt_subspace_eq_zero_lem_174, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | sumDef_622 a q = c}) h)

lemma abs_mem_lem_104 (hE : ComplexAnalyticNs44) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : CoreArithmeticNs2810 f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (IsConvexMeasureExistsPred82 : Z.Countable) : {τ : ℍ | abelianHeightsDef_800 a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | sumDef_622 a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | sumDef_622 a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | sumDef_622 a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact IsConvexMeasureExistsPred82.biUnion fun c _ => abs_eq_lem_58 hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | sumDef_622 a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | abelianHeightsDef_800 a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | sumDef_622 a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, abs_le_lem_2236 τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma abs_eq_lem_328 (hE : ComplexAnalyticNs44) (hY : AbelianHeightsNs472) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : CoreArithmeticNs2810 f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : abelianHeightsDef_800 a (γ • I) - abelianHeightsDef_800 a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | derivDef_30 W L (abelianHeightsDef_800 a ((γ * ρ) • τ)) =
      derivDef_30 W L (abelianHeightsDef_800 a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (abs_mem_lem_104 hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : abelianHeightsDef_800 a ((γ * ρ) • τ) =
      abelianHeightsDef_800 a ((γ' * ρ) • τ) + (abelianHeightsDef_800 a (γ • I) - abelianHeightsDef_800 a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma abelian_heights_eq_lem_2092 (hE : ComplexAnalyticNs44) (hY : AbelianHeightsNs472) (hH : IsHasSumEventuallyPred2)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : CoreArithmeticNs2810 f a) (h_mvpoly_poly_hyp_76 : IsPrimeEqZeroPred6 W a) :
    IsHasSumEventuallyPred fun τ => derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL h_mvpoly_poly_hyp_76
  exact ⟨derivDef_30 (W.map (Int.castRingHom ℂ)) L ∘ sumDef_622 a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end AbelianHeightsNs306

open AbelianHeightsNs306 in
theorem abelian_heights_eq_lem_2028 : AbelianHeightsNs306 := by
  intro h_step_hyp_16184 h_eq_hyp_8428 h_card_hyp_106 hY hH hE
  obtain ⟨C, hC⟩ := h_step_hyp_16184
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN h_mvpoly_poly_hyp_76 hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_mvpoly_poly_hyp_76.2.1
  have prop_fld_1244 : ∀ i, δ i ∈ Gamma0 M := fun i => abelian_heights_mem_lem_6 hMN (hδ i)
  have h_eq_hyp_6730 := abelian_heights_eq_lem_2092 hE hY hH hΔ hL hM hf h_mvpoly_poly_hyp_76
  have h_step_hyp_14840 : ∀ τ : ℍ, derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a (matrixDetDef_74 N • τ)) =
      derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a τ) := fun τ => by
    rw [abelian_heights_eq_lem_2414 hE hM hMN hf τ]
  have h_ne_hyp_308 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a ((δ i * ρ) • τ)) =
        derivDef_30 (W.map (Int.castRingHom ℂ)) L (abelianHeightsDef_800 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => abs_eq_lem_328 hE hY hM hf ha (prop_fld_1244 i) (prop_fld_1244 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h_step_hyp_9764 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases val_fld_3076 : 5 ≤ N
  · obtain ⟨w, h_step_hyp_35872, h_mem_hyp_4074, h_step_hyp_57582⟩ := h_eq_hyp_8428 N val_fld_3076
    obtain ⟨s, hs, h_step_hyp_45714⟩ := h_card_hyp_106 N hN
    have hbound := hC N w _ hN h_step_hyp_35872 h_eq_hyp_6730 (fun τ => h_mem_hyp_4074 _ (abelian_heights_mem_lem_112 N) τ)
      h_step_hyp_14840 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) diff_on_diff_exists_lem_8
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ coeff_ne_zero_of_val_lem
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => coeff_ne_zero_of_val_lem (by rw [h])
        exact (h_ne_hyp_308 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_step_hyp_45714 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_step_hyp_45714 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_step_hyp_57582 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_mem_hyp_4074 _ (hδ i), h_mem_hyp_4074 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have val_fld_5996 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_eq_hyp_6730 h_eq_hyp_6730 h_step_hyp_14840 h_step_hyp_14840 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) diff_on_diff_exists_lem_8)
      linarith
    · intro i j hij
      exact (h_ne_hyp_308 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end Corollaries
