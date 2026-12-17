import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane ModularForm Filter Topology MatrixGroups SlashInvariantForm
  SlashInvariantFormClass Real Polynomial

namespace aux_sym_8266.aux_sym_6392.PolyMatrixNs14

noncomputable section

def auxDef_220 (L : PeriodPair) : (Fin 2 → ℤ) ≃ L.lattice :=
  (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv)

lemma aux_eq_lem_226 (L : PeriodPair) (v : Fin 2 → ℤ) :
    ((auxDef_220 L v : L.lattice) : ℂ) = (v 1 : ℂ) * L.ω₁ + (v 0 : ℂ) * L.ω₂ := by
  show ((L.latticeEquivProd.symm (v 1, v 0) : L.lattice) : ℂ) = _
  rw [PeriodPair.latticeEquiv_symm_apply]

lemma sum_eq_of_complex_lem_37 (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ))
    (k : ℕ) : L.G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
  rw [PeriodPair.G, ← (auxDef_220 L).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [aux_eq_lem_226, h1, h2, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  congr 2
  ring

lemma complex_eq_lem_461 (k : ℕ) (hk : 3 ≤ k) (τ : ℍ) :
    ModularForm.E hk τ = (1 / 2 : ℂ) * _root_.eisensteinSeries (N := 1) 0 k τ := rfl

lemma eq_of_complex_lem_659 (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ)) (k : ℕ)
    (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * ModularForm.E hk τ := by
  rw [sum_eq_of_complex_lem_37 L τ h1 h2, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    complex_eq_lem_461]
  ring

lemma aux_eq_lem_8545 (L L' : PeriodPair) (s : ℂ) (h1 : L'.ω₁ = s * L.ω₁) (h2 : L'.ω₂ = s * L.ω₂)
    (k : ℕ) : L'.G k = (s ^ k)⁻¹ * L.G k := by
  let e : L.lattice ≃ L'.lattice :=
    L.latticeEquivProd.toEquiv.trans L'.latticeEquivProd.symm.toEquiv
  have he : ∀ l : L.lattice, ((e l : L'.lattice) : ℂ) = s * l := by
    intro l
    have hl := L.latticeEquiv_symm_apply (L.latticeEquivProd l)
    rw [LinearEquiv.symm_apply_apply] at hl
    show ((L'.latticeEquivProd.symm (L.latticeEquivProd l) : L'.lattice) : ℂ) = _
    rw [PeriodPair.latticeEquiv_symm_apply, h1, h2, hl]
    ring
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [he, mul_pow, mul_inv]

lemma tendsto_nhds_lem_302 : Tendsto (fun z : ℍ => E₄ z) atImInfty (𝓝 1) := by
  have h_step_14166 := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hT := (h_step_14166.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ ↦ SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero)
  have h0 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp [UpperHalfPlane.qExpansion_coeff] at h0
  rw [h0] at hT
  exact hT

lemma aux_lem_22039 : aux_sym_8266.aux_sym_6392.U.complexDef_490 := by
  intro c
  by_contra h_step_10306
  have aux_sym_8036 : ∀ τ : ℍ, E₄ τ ^ 3 ≠ c * ModularForm.discriminant τ := fun τ h => h_step_10306 ⟨τ, h⟩
  let D : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hD : ∀ z, D z = E₄ z ^ 3 - c * ModularForm.discriminant z := by
    intro z
    have hp : (E₄.pow 3) z = E₄ z ^ 3 := by
      rw [ModularForm.coe_pow]
      rfl
    simp [D, CuspForm.coe_discriminant, hp]
  have h_step_31870 : ∀ z, D z ≠ 0 := fun z => by rw [hD]; exact sub_ne_zero.mpr (aux_sym_8036 z)
  have h_step_14951 : ∀ γ : SL(2, ℤ), (fun z ↦ ModularForm.discriminant z / D z) ∣[(0:ℤ)] γ =
      fun z ↦ ModularForm.discriminant z / D z := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑CuspForm.discriminant / ⇑D) ∣[(12:ℤ) - 12] γ = ⇑CuspForm.discriminant / ⇑D
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hγ]
  have hΔ : Tendsto (fun z => ModularForm.discriminant z) atImInfty (𝓝 0) :=
    discriminant_isZeroAtImInfty
  have hD1 : Tendsto (fun z => D z) atImInfty (𝓝 1) := by
    simp_rw [hD]
    simpa using (tendsto_nhds_lem_302.pow 3).sub (hΔ.const_mul c)
  have htend : Tendsto (fun z ↦ ModularForm.discriminant z / D z) atImInfty (𝓝 0) := by
    have := hΔ.div hD1 one_ne_zero
    rw [zero_div] at this
    exact this
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun z := ModularForm.discriminant z / D z
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ h_step_14951 γ
      holo' := CuspForm.discriminant.holo'.div D.holo' h_step_31870
      bdd_at_cusps' {c'} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [h_step_14951 γ]
        exact htend.isBigO_one ℝ }
  obtain ⟨k, hk⟩ := ModularFormClass.levelOne_weight_zero_const F
  have hF : Tendsto (⇑F) atImInfty (𝓝 0) := htend
  rw [hk] at hF
  have aux_sym_6142 : k = 0 := tendsto_const_nhds_iff.mp hF
  have h3 : ModularForm.discriminant UpperHalfPlane.I / D UpperHalfPlane.I = 0 := by
    have := congrFun hk UpperHalfPlane.I
    rw [aux_sym_6142] at this
    exact this
  exact div_ne_zero (discriminant_ne_zero _) (h_step_31870 _) h3

def complexDef_625 (a b : ℂ) (h : 0 < (b / a).im) : PeriodPair where
  ω₁ := a
  ω₂ := b
  indep := by
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have hst' : (s : ℂ) + (t : ℂ) * (b / a) = 0 := by
      rw [Complex.real_smul, Complex.real_smul] at hst
      field_simp
      linear_combination hst
    have aux_sym_6739 := congrArg Complex.im hst'
    have aux_sym_8919 := congrArg Complex.re hst'
    simp at aux_sym_6739 aux_sym_8919
    have ht : t = 0 := by
      rcases aux_sym_6739 with h1 | h1
      · exact h1
      · exact absurd h1 h.ne'
    subst ht
    simpa using aux_sym_8919

lemma aux_ne_zero_lem_702 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

lemma aux_sym_70 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h0
  have h1 := aux_ne_zero_lem_702 L
  have hr : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have hω : L.ω₂ = ((L.ω₂ / L.ω₁).re : ℂ) * L.ω₁ := by
    rw [← hr]
    field_simp
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination -hω)
  norm_num at this

lemma aux_eq_lem_9743 (L L' : PeriodPair) (a b c d : ℤ) (aux_sym_6395 : (a * d - b * c) ^ 2 = 1)
    (h1 : L'.ω₁ = c * L.ω₂ + d * L.ω₁) (h2 : L'.ω₂ = a * L.ω₂ + b * L.ω₁) :
    L'.lattice = L.lattice := by
  have hdet' : ((a : ℂ) * d - b * c) ^ 2 = 1 := by exact_mod_cast aux_sym_6395
  apply le_antisymm
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · exact PeriodPair.mem_lattice.mpr ⟨d, c, by rw [h1]; ring⟩
    · exact PeriodPair.mem_lattice.mpr ⟨b, a, by rw [h2]; ring⟩
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · refine PeriodPair.mem_lattice.mpr ⟨(a * d - b * c) * a, -((a * d - b * c) * c), ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₁ * hdet'
    · refine PeriodPair.mem_lattice.mpr ⟨-((a * d - b * c) * b), (a * d - b * c) * d, ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₂ * hdet'

lemma aux_lt_lem_8 (L : PeriodPair) : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
    0 < (L'.ω₂ / L'.ω₁).im := by
  rcases lt_or_gt_of_ne (aux_sym_70 L) with h | h
  · have h' : 0 < (-L.ω₂ / L.ω₁).im := by
      rw [neg_div, Complex.neg_im]
      linarith
    refine ⟨complexDef_625 L.ω₁ (-L.ω₂) h', ?_, h'⟩
    exact aux_eq_lem_9743 L _ (-1) 0 0 1 (by norm_num) (by simp [complexDef_625]) (by simp [complexDef_625])
  · exact ⟨L, rfl, h⟩

lemma aux_lem_16538 : aux_sym_8266.aux_sym_6392.U.auxDef_6140 := by
  intro h_step_43083
  obtain ⟨L, hL, hpos⟩ := aux_lt_lem_8 h_step_43083
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, hpos⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have h1 := aux_ne_zero_lem_702 L
  have hcoe : ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    show _ = _
    have e1 : (g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁ = ((g 0 0 : ℂ) * (L.ω₂ / L.ω₁) + g 0 1) * L.ω₁ := by
      field_simp
    have e2 : (g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁ = ((g 1 0 : ℂ) * (L.ω₂ / L.ω₁) + g 1 1) * L.ω₁ := by
      field_simp
    rw [e1, e2, mul_div_mul_right _ _ h1]
  have h_step_47541 : 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im := by
    rw [← hcoe]
    exact (g • τ).im_pos
  refine ⟨complexDef_625 _ _ h_step_47541, ?_, ?_⟩
  · rw [← hL]
    refine aux_eq_lem_9743 L _ (g 0 0) (g 0 1) (g 1 0) (g 1 1) ?_ rfl rfl
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    rw [this]
    norm_num
  · show 0 < _ ∧ _ ∧ _
    change 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im ∧ |(((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).re| ≤ 1 / 2 ∧ 1 ≤ ‖((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)‖
    rw [← hcoe]
    refine ⟨(g • τ).im_pos, hg.2, ?_⟩
    have hn := hg.1
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]

lemma aux_eq_lem_13395 (L L' : PeriodPair) (h : L.lattice = L'.lattice) (k : ℕ) : L.G k = L'.G k := by
  unfold PeriodPair.G
  rw [h]

lemma aux_lem_24597 : aux_sym_8266.aux_sym_6392.U.complexDef_374 := by
  intro L τ h1 h2
  exact ⟨eq_of_complex_lem_659 L τ h1 h2 4 (by norm_num), eq_of_complex_lem_659 L τ h1 h2 6 (by norm_num)⟩

lemma aux_lem_30681 : aux_sym_8266.aux_sym_6392.U.complexDef_173 := by
  intro L L' s _ h1 h2
  simp only [PeriodPair.g₂, PeriodPair.g₃, aux_eq_lem_8545 L L' s h1 h2, inv_pow]
  constructor <;> ring

lemma aux_eq_lem_11475 : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have aux_sym_10146 : Nat.choose 6 3 = 20 := by decide
  have aux_sym_10046 : Nat.choose 6 4 = 15 := by decide
  have aux_sym_4544 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, h5, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544]

lemma complex_eq_lem_628 : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : _root_.bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6 : ℕ) ≠ 1)]
    exact aux_eq_lem_11475
  have e : (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 := by norm_num
  rw [e] at h
  rw [h]
  norm_num [hb, Nat.factorial]
  ring

lemma complex_ne_zero_lem_22 (A B a b : ℂ) (hA : A ^ 3 ≠ 27 * B ^ 2) (ha : a ^ 3 ≠ 27 * b ^ 2)
    (hr : A ^ 3 * b ^ 2 = a ^ 3 * B ^ 2) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ ^ 4 * A = a ∧ s⁻¹ ^ 6 * B = b := by
  have hμ : ∃ μ : ℂ, μ ≠ 0 ∧ μ ^ 2 * A = a ∧ μ ^ 3 * B = b := by
    by_cases ha0 : a = 0
    · subst ha0
      have aux_sym_989 : b ≠ 0 := fun h => ha (by rw [h]; ring)
      have h_step_37854 : A = 0 := by
        have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) aux_sym_989
      subst h_step_37854
      have hB0 : B ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b / B) (by norm_num : 0 < 3)
      refine ⟨μ, ?_, by ring, ?_⟩
      · rintro rfl
        simp [eq_comm, aux_sym_989, hB0] at hμ
      · rw [hμ]
        field_simp
    by_cases aux_sym_989 : b = 0
    · subst aux_sym_989
      have hB0 : B = 0 := by
        have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ha0
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
      subst hB0
      have h_step_37854 : A ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a / A) (by norm_num : 0 < 2)
      refine ⟨μ, ?_, ?_, by ring⟩
      · rintro rfl
        simp [eq_comm, ha0, h_step_37854] at hμ
      · rw [hμ]
        field_simp
    have h_step_37854 : A ≠ 0 := by
      rintro rfl
      have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact hA (by rw [pow_eq_zero_iff (by norm_num) |>.mp h]; ring)
    have hB0 : B ≠ 0 := by
      rintro rfl
      have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact h_step_37854 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact aux_sym_989 (pow_eq_zero_iff (by norm_num) |>.mp h)
    have h_step_37978 : B * a ≠ 0 := mul_ne_zero hB0 ha0
    refine ⟨b * A / (B * a), div_ne_zero (mul_ne_zero aux_sym_989 h_step_37854) h_step_37978, ?_, ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h_step_37978)]
      linear_combination hr
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 h_step_37978)]
      linear_combination b * B * hr
  obtain ⟨μ, hμ0, h2, h3⟩ := hμ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [eq_comm, hμ0] at hx
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_, ?_⟩
  · rw [inv_inv, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx, h2]
  · rw [inv_inv, show x ^ 6 = (x ^ 2) ^ 3 by ring, hx, h3]

lemma aux_lem_26261 : aux_sym_8266.aux_sym_6392.U.aux_sym_4540 := by
  intro g2 aux_sym_8244 hdisc
  have hd : g2 ^ 3 - 27 * aux_sym_8244 ^ 2 ≠ 0 := sub_ne_zero.mpr hdisc
  set c : ℂ := 1728 * g2 ^ 3 / (g2 ^ 3 - 27 * aux_sym_8244 ^ 2) with h_step_47321
  have hc : c * (g2 ^ 3 - 27 * aux_sym_8244 ^ 2) = 1728 * g2 ^ 3 := by
    rw [h_step_47321]
    field_simp
  obtain ⟨τ, hτ⟩ := aux_lem_22039 c
  have aux_sym_10106 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * ModularForm.discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  set α : ℂ := 60 * (2 * riemannZeta 4) with h_step_15877
  set β : ℂ := 140 * (2 * riemannZeta 6) with h_step_28129
  have hα : α ^ 3 = 27 * β ^ 2 := by
    rw [h_step_15877, h_step_28129, riemannZeta_four, complex_eq_lem_628]
    ring
  have hβ : β ≠ 0 := by
    rw [h_step_28129, complex_eq_lem_628]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ)
      (by norm_num)))
  have hτ1 : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  let h_step_43083 : PeriodPair := complexDef_625 1 τ hτ1
  have hG := aux_lem_24597 h_step_43083 τ rfl rfl
  have hA : h_step_43083.g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, h_step_15877]
    ring
  have hB : h_step_43083.g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, h_step_28129]
    ring
  have hAB : (α * E₄ τ) ^ 3 ≠ 27 * (β * E₆ τ) ^ 2 := by
    intro h
    apply mul_ne_zero (mul_ne_zero (by norm_num : (27 * 1728 : ℂ) ≠ 0) (pow_ne_zero 2 hβ)) hΔ
    linear_combination h - E₄ τ ^ 3 * hα + 27 * β ^ 2 * aux_sym_10106
  have hrel : (α * E₄ τ) ^ 3 * aux_sym_8244 ^ 2 = g2 ^ 3 * (β * E₆ τ) ^ 2 := by
    linear_combination aux_sym_8244 ^ 2 * E₄ τ ^ 3 * hα - β ^ 2 * (g2 ^ 3 - 27 * aux_sym_8244 ^ 2) * hτ -
      β ^ 2 * ModularForm.discriminant τ * hc - g2 ^ 3 * β ^ 2 * aux_sym_10106
  obtain ⟨s, hs, aux_sym_4074, h_step_49251⟩ := complex_ne_zero_lem_22 _ _ g2 aux_sym_8244 hAB hdisc hrel
  have h_step_52148 : 0 < ((s * τ) / (s * 1)).im := by
    rw [mul_div_mul_left _ _ hs, div_one]
    exact τ.im_pos
  let L1 : PeriodPair := complexDef_625 (s * 1) (s * τ) h_step_52148
  have aux_sym_9897 := aux_lem_30681 h_step_43083 L1 s hs rfl rfl
  obtain ⟨L, hL, h_step_23599⟩ := aux_lem_16538 L1
  refine ⟨L, ?_, ?_, h_step_23599⟩
  · rw [PeriodPair.g₂, aux_eq_lem_13395 L L1 hL, ← PeriodPair.g₂, aux_sym_9897.1, hA, aux_sym_4074]
  · rw [PeriodPair.g₃, aux_eq_lem_13395 L L1 hL, ← PeriodPair.g₃, aux_sym_9897.2, hB, h_step_49251]

lemma eq_of_complex_lem_567 (l r P Q : ℂ) (hr : 3 * r = -(1 + l)) (hP : P = 3 * r ^ 2 - l)
    (hQ : Q = l * r - 2 * r ^ 3) :
    (X + C r) ^ 3 - C P * (X + C r) - C Q = X * (X - 1) * (X - C l) := by
  subst hP hQ
  have h3 : (3 : ℂ[X]) * C r = -(1 + C l) := by
    have := congrArg (C : ℂ → ℂ[X]) hr
    simp only [map_mul, map_neg, map_add, map_one] at this
    have aux_sym_7858 : (C 3 : ℂ[X]) = 3 := map_ofNat C 3
    rw [aux_sym_7858] at this
    exact this
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * h3

lemma aux_lem_29036 : aux_sym_8266.aux_sym_6392.U.complexDef_67 := by
  intro l h_step_17229 aux_sym_2961
  set r : ℂ := aux_decl_67 l / 3 with h_step_19755
  have hr : 3 * r = -(1 + l) := by
    rw [h_step_19755, aux_decl_67]
    ring
  set P : ℂ := 3 * r ^ 2 - l with hP
  set Q : ℂ := l * r - 2 * r ^ 3 with hQ
  have hdisc : (4 * P) ^ 3 - 27 * (4 * Q) ^ 2 = 16 * l ^ 2 * (l - 1) ^ 2 := by
    have hr' : r = -(1 + l) / 3 := by linear_combination hr / 3
    rw [hP, hQ, hr']
    ring
  have aux_sym_8036 : (4 * P) ^ 3 ≠ 27 * (4 * Q) ^ 2 := by
    intro h
    have : 16 * l ^ 2 * (l - 1) ^ 2 = 0 := by rw [← hdisc, h]; ring
    have h_step_33329 : l - 1 ≠ 0 := sub_ne_zero.mpr aux_sym_2961
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h_step_17229)) (pow_ne_zero 2 h_step_33329) this
  obtain ⟨L, h2, h3, h_step_23599⟩ := aux_lem_26261 (4 * P) (4 * Q) aux_sym_8036
  refine ⟨L, h_step_23599, ?_⟩
  rw [aux_sym_8266.aux_sym_6392.aux_sym_1134, h2, h3, f]
  have e1 : 4 * P / 4 = P := by ring
  have e2 : 4 * Q / 4 = Q := by ring
  rw [e1, e2]
  exact eq_of_complex_lem_567 l r P Q hr hP hQ

end

end aux_sym_8266.aux_sym_6392.PolyMatrixNs14

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.PolyMatrixNs14

theorem aux_lem_19717 : aux_sym_8266.aux_sym_6392.U.complexDef_490 := aux_lem_22039

theorem aux_lem_7643 : aux_sym_8266.aux_sym_6392.U.complexDef_374 := aux_lem_24597

theorem aux_lem_6286 : aux_sym_8266.aux_sym_6392.U.complexDef_173 := aux_lem_30681

theorem aux_lem_9459 : aux_sym_8266.aux_sym_6392.U.auxDef_6140 := aux_lem_16538

theorem aux_lem_19748 : aux_sym_8266.aux_sym_6392.U.aux_sym_4540 := aux_lem_26261

theorem aux_lem_24018 : aux_sym_8266.aux_sym_6392.U.complexDef_67 := aux_lem_29036

end aux_sym_8266.aux_sym_6392
