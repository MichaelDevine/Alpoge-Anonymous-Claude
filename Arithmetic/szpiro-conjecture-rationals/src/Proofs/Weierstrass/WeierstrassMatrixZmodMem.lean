module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs3588

lemma aux_mem_lem_171 {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma aux_mem_lem_2148 (N : ℕ) : aux_sym_9510 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [aux_sym_9510]

lemma aux_eq_lem_1276 (N : ℕ) :
    aux_sym_9510 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [aux_sym_9510, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma aux_eq_lem_12421 (hE : AuxNs1700) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : AuxNs4803 f a) (τ : ℍ) :
    aux_sym_10246 a (aux_sym_9510 N • τ) = aux_sym_10246 a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : aux_sym_9510 N ∈ Gamma0 M := aux_mem_lem_171 hMN (aux_mem_lem_2148 N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have aux_sym_6739 : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, aux_sym_6739]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => aux_sym_10246 a (aux_sym_9510 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => aux_sym_10246 a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, aux_eq_lem_1276, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => aux_sym_10246 a (aux_sym_9510 N • ModularGroup.S • τ') -
      aux_sym_10246 a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, aux_sym_10246 a (aux_sym_9510 N • ModularGroup.S • τ') -
      aux_sym_10246 a (ModularGroup.S • τ') = aux_sym_10246 a (aux_sym_9510 N • τ) - aux_sym_10246 a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma complex_dist_mem_lem_13 (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma dist_eq_of_complex_lem (hE : AuxNs1700) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : AuxNs4803 f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | complexSumDef_70 a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, aux_sym_2511, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have aux_sym_6647 : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := aux_sym_2511 1 τ
      have hc : (fun z : ℂ => aux_sym_10246 a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (complex_dist_mem_lem_13 _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [aux_sym_6647, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | complexSumDef_70 a q = c}) h)

lemma mem_of_complex_lem_50 (hE : AuxNs1700) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : AuxNs4803 f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (aux_sym_5944 : Z.Countable) : {τ : ℍ | aux_sym_10246 a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | complexSumDef_70 a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | complexSumDef_70 a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | complexSumDef_70 a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact aux_sym_5944.biUnion fun c _ => dist_eq_of_complex_lem hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | complexSumDef_70 a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | aux_sym_10246 a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | complexSumDef_70 a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, complex_dist_mem_lem_13 τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma of_weierstrass_complex_lem_2 (hE : AuxNs1700) (hY : aux_sym_8694) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : AuxNs4803 f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : aux_sym_10246 a (γ • I) - aux_sym_10246 a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | weierstrassComplexDef_5 W L (aux_sym_10246 a ((γ * ρ) • τ)) =
      weierstrassComplexDef_5 W L (aux_sym_10246 a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (mem_of_complex_lem_50 hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : aux_sym_10246 a ((γ * ρ) • τ) =
      aux_sym_10246 a ((γ' * ρ) • τ) + (aux_sym_10246 a (γ • I) - aux_sym_10246 a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma complex_of_weierstrass_lem_3 (hE : AuxNs1700) (hY : aux_sym_8694) (hH : weierstrassComplexEventuallyDef_2)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : AuxNs4803 f a) (h_step_26054 : weierstrassPrimeDef_23 W a) :
    complexEventuallyNhdsDef_15 fun τ => weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL h_step_26054
  exact ⟨weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L ∘ complexSumDef_70 a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end AuxNs3588

open AuxNs3588 in
theorem aux_lem_20867 : AuxNs3588 := by
  intro h_step_14264 h_step_48224 h_step_32847 hY hH hE
  obtain ⟨C, hC⟩ := h_step_14264
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN h_step_26054 hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := h_step_26054.2.1
  have aux_sym_6035 : ∀ i, δ i ∈ Gamma0 M := fun i => aux_mem_lem_171 hMN (hδ i)
  have h_step_38627 := complex_of_weierstrass_lem_3 hE hY hH hΔ hL hM hf h_step_26054
  have h_step_13089 : ∀ τ : ℍ, weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a (aux_sym_9510 N • τ)) =
      weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a τ) := fun τ => by
    rw [aux_eq_lem_12421 hE hM hMN hf τ]
  have h_step_37739 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a ((δ i * ρ) • τ)) =
        weierstrassComplexDef_5 (W.map (Int.castRingHom ℂ)) L (aux_sym_10246 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => of_weierstrass_complex_lem_2 hE hY hM hf ha (aux_sym_6035 i) (aux_sym_6035 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aux_sym_5417 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h_step_8586 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases aux_sym_5204 : 5 ≤ N
  · obtain ⟨w, h_step_31652, h_step_52369, h_step_50958⟩ := h_step_48224 N aux_sym_5204
    obtain ⟨s, hs, h_step_40363⟩ := h_step_32847 N hN
    have hbound := hC N w _ hN h_step_31652 h_step_38627 (fun τ => h_step_52369 _ (aux_mem_lem_2148 N) τ)
      h_step_13089 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) aux_sym_5417
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ aux_sym_8036
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => aux_sym_8036 (by rw [h])
        exact (h_step_37739 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (h_step_40363 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (h_step_40363 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((h_step_50958 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, h_step_52369 _ (hδ i), h_step_52369 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have aux_sym_9796 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN h_step_38627 h_step_38627 h_step_13089 h_step_13089 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) aux_sym_5417)
      linarith
    · intro i j hij
      exact (h_step_37739 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end AuxNs3019
