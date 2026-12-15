module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open PeriodPair MeasureTheory Set Filter Topology

private noncomputable def abelianHeightsDef_512 (L : PeriodPair) : PeriodPair where
  ω₁ := starRingEnd ℂ L.ω₁
  ω₂ := starRingEnd ℂ L.ω₂
  indep := LinearIndependent.pair_iff.2 fun s t h => LinearIndependent.pair_iff.1 L.indep s t (by
    simpa [Complex.real_smul] using congrArg (starRingEnd ℂ) h)

private lemma abelian_heights_iff_lem_80 {L : PeriodPair} {z : ℂ} :
    z ∈ (abelianHeightsDef_512 L).lattice ↔ starRingEnd ℂ z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_512]
  exact ⟨fun ⟨m, n, h⟩ => ⟨m, n, by simp [← h]⟩,
    fun ⟨m, n, h⟩ => ⟨m, n, by rw [← Complex.conj_conj z, ← h]; simp⟩⟩

private lemma abelian_heights_eq_lem_2264 (L : PeriodPair) (n : ℕ) :
    (abelianHeightsDef_512 L).G n = starRingEnd ℂ (L.G n) := by
  let e : L.lattice ≃ (abelianHeightsDef_512 L).lattice :=
    ⟨fun l => ⟨starRingEnd ℂ l, abelian_heights_iff_lem_80.2 (by simp)⟩,
      fun l => ⟨starRingEnd ℂ l, abelian_heights_iff_lem_80.1 l.2⟩, fun l => by simp, fun l => by simp⟩
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum, ← e.tsum_eq]
  simp [e]

private lemma abelian_heights_le_lem_818 (hrec : IsSumLePred36) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    ∀ n, 3 ≤ n → starRingEnd ℂ (L.G n) = L.G n := by
  have h4 : starRingEnd ℂ (L.G 4) = L.G 4 := by
    have h : starRingEnd ℂ (60 * L.G 4) = 60 * L.G 4 := h₂
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  have core_arithmetic_eq_lem_23628 : starRingEnd ℂ (L.G 6) = L.G 6 := by
    have h : starRingEnd ℂ (140 * L.G 6) = 140 * L.G 6 := h₃
    rw [map_mul, map_ofNat] at h
    exact mul_left_cancel₀ (by norm_num) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
  · obtain rfl : n = 2 * k := by omega
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h_le_hyp_14932
    · exact h4
    · exact core_arithmetic_eq_lem_23628
    have key : starRingEnd ℂ (((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k))) =
        ((2 * k + 1) * (k - 3) : ℂ) * ((2 * k - 1) * L.G (2 * k)) := by
      rw [hrec L k h_le_hyp_14932, map_mul, map_sum, map_ofNat]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      simp [map_ofNat, ih (2 * m) (by omega) (by omega), ih (2 * (k - m)) (by omega) (by omega)]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at key
    have hk : (k : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : k ≠ 3))
    have schemes_curves_mem_lem_272 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
    have core_arithmetic_eq_lem_1694 : (2 * k - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
    exact mul_left_cancel₀ core_arithmetic_eq_lem_1694 (mul_left_cancel₀ (mul_ne_zero schemes_curves_mem_lem_272 hk) key)
  · rw [L.G_eq_zero_of_odd n ho, map_zero]

private lemma abelian_heights_eq_lem_290 (hrec : IsSumLePred36) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) :
    (fun z => L.weierstrassPExcept 0 z - (abelianHeightsDef_512 L).weierstrassPExcept 0 z) =ᶠ[𝓝 0]
      0 := by
  have h2 := (abelianHeightsDef_512 L).hasFPowerSeriesAt_weierstrassPExcept 0
  have h_step_hyp_40776 : (fun i : ℕ => if i = 0 then (abelianHeightsDef_512 L).weierstrassPExcept 0 0 else
      (i + 1) * (abelianHeightsDef_512 L).sumInvPow 0 (i + 2)) =
      fun i : ℕ => if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2) := by
    funext i
    split_ifs with hi
    · simp
    · rw [PeriodPair.sumInvPow_zero, PeriodPair.sumInvPow_zero, abelian_heights_eq_lem_2264,
        abelian_heights_le_lem_818 hrec L h₂ h₃ _ (by omega)]
  rw [h_step_hyp_40776] at h2
  have h3 := (L.hasFPowerSeriesAt_weierstrassPExcept 0).sub h2
  rw [sub_self] at h3
  filter_upwards [h3.eventually_eq_zero] with z hz
  simpa using hz

private lemma abelian_heights_eq_lem_104 (hrec : IsSumLePred36) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∉ L.lattice) (hz' : z ∉ (abelianHeightsDef_512 L).lattice) :
    L.weierstrassP z = (abelianHeightsDef_512 L).weierstrassP z := by
  set L' := abelianHeightsDef_512 L
  have hc (M : PeriodPair) : (M.lattice : Set ℂ).Countable := Set.countable_coe_iff.1
    (Countable.of_equiv (ℤ × ℤ) M.latticeEquivProd.toEquiv.symm)
  have hS := ((hc L).union (hc L')).mono (sdiff_subset (t := {0}))
  have hU := (hS.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hF : AnalyticOnNhd ℂ (fun z => L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z)
      (((L.lattice : Set ℂ) ∪ L'.lattice) \ {0})ᶜ := fun w hw =>
    (L.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inl h.1, h.2⟩).sub
      (L'.analyticOnNhd_weierstrassPExcept 0 w fun h => hw ⟨Or.inr h.1, h.2⟩)
  have h_step_hyp_21172 := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU (fun h => h.2 rfl)
    (abelian_heights_eq_lem_290 hrec L h₂ h₃) (fun h => h.1.elim hz hz')
  have e1 := L.weierstrassPExcept_add 0 z
  have e2 := L'.weierstrassPExcept_add 0 z
  simp only [ZeroMemClass.coe_zero] at e1 e2
  rw [← e1, ← e2, sub_eq_zero.1 h_step_hyp_21172]

private lemma abelian_heights_mem_lem_44 (hrec : IsSumLePred36) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {l : ℂ}
    (hl : l ∈ (abelianHeightsDef_512 L).lattice) : l ∈ L.lattice := by
  by_contra h_step_hyp_45838
  set L' := abelianHeightsDef_512 L
  have hnhds : ((L'.lattice : Set ℂ) \ {l} ∪ L.lattice)ᶜ ∈ 𝓝 l :=
    ((L'.isClosed_of_subset_lattice sdiff_subset).union L.isClosed_lattice).isOpen_compl.mem_nhds
      fun h => h.elim (fun h => h.2 rfl) h_step_hyp_45838
  have heq : L'.weierstrassP =ᶠ[𝓝[≠] l] L.weierstrassP := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz h_log_height_finrank_le_hyp
    exact (abelian_heights_eq_lem_104 hrec L h₂ h₃ (fun h => hz (Or.inr h))
      (fun h => hz (Or.inl ⟨h, h_log_height_finrank_le_hyp⟩))).symm
  have hnn := (L.analyticOnNhd_weierstrassP l h_step_hyp_45838).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr heq, L'.order_weierstrassP l hl] at hnn
  exact absurd hnn (by decide)

private lemma abelian_heights_mem_lem_22 (hrec : IsSumLePred36) (L : PeriodPair)
    (h₂ : starRingEnd ℂ L.g₂ = L.g₂) (h₃ : starRingEnd ℂ L.g₃ = L.g₃) {z : ℂ}
    (hz : z ∈ L.lattice) : starRingEnd ℂ z ∈ L.lattice :=
  abelian_heights_mem_lem_44 hrec L h₂ h₃ (by rw [abelian_heights_iff_lem_80, Complex.conj_conj]; exact hz)

private def matrixLinearDef_72 (L : PeriodPair) (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) :
    L.lattice ≃ L.lattice where
  toFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  invFun l := ⟨starRingEnd ℂ l, hL l l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

private lemma abelian_heights_eq_lem_1280 (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z) := by
  rw [weierstrassP, weierstrassP, Complex.conj_tsum, ← (matrixLinearDef_72 L hL).tsum_eq]
  exact tsum_congr fun l => by simp [matrixLinearDef_72]

private lemma deriv_eq_lem_268 (L : PeriodPair)
    (hL : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.derivWeierstrassP z) := by
  rw [derivWeierstrassP, derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← (matrixLinearDef_72 L hL).tsum_eq]
  exact congrArg _ (tsum_congr fun l => by simp [matrixLinearDef_72, map_ofNat])

private lemma deriv_eq_zero_lem_140 (L : PeriodPair) {h : ℂ} (h2 : 2 * h ∈ L.lattice) :
    L.derivWeierstrassP h = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
  rw [show h - ((⟨2 * h, h2⟩ : L.lattice) : ℂ) = -h by simp; ring,
    L.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

private lemma abelian_heights_eq_lem_796 {g₂ g₃ x y : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hxy : x ≠ y) : 4 * (x ^ 2 + x * y + y ^ 2) = g₂ := by
  have h : (x - y) * (4 * (x ^ 2 + x * y + y ^ 2) - g₂) = 0 := by linear_combination hx - hy
  linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)

private lemma abelian_heights_eq_zero_lem_86 {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : x + y + z = 0 := by
  have h : (y - z) * (x + y + z) = 0 := by
    linear_combination (abelian_heights_eq_lem_796 hx hy hxy - abelian_heights_eq_lem_796 hx hz hxz) / 4
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz)

private lemma abelian_heights_ne_zero_lem_136 {g₂ g₃ x y z : ℂ} (hx : 4 * x ^ 3 - g₂ * x - g₃ = 0)
    (hy : 4 * y ^ 3 - g₂ * y - g₃ = 0) (hz : 4 * z ^ 3 - g₂ * z - g₃ = 0) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) : 12 * x ^ 2 - g₂ ≠ 0 ∧ g₂ - 3 * x ^ 2 ≠ 0 := by
  have h1 := abelian_heights_eq_lem_796 hx hy hxy
  have hs := abelian_heights_eq_zero_lem_86 hx hy hz hxy hxz hyz
  constructor
  · rw [show 12 * x ^ 2 - g₂ = 4 * (x - y) * (x - z) by linear_combination h1 + 4 * (x - y) * hs]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hxy)) (sub_ne_zero.2 hxz)
  · rw [show g₂ - 3 * x ^ 2 = (y - z) ^ 2 by linear_combination -h1 + (x + 3 * y - z) * hs]
    exact pow_ne_zero 2 (sub_ne_zero.2 hyz)

private lemma abelian_heights_prop_lem_24 (L : PeriodPair) {α β : ℚ} {z : ℂ} (hz : z = α * L.ω₁ + β * L.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ L.lattice :=
  hz ▸ mul_ω₁_add_mul_ω₂_mem_lattice.not.mpr h

private lemma abelian_heights_eq_zero_of_deriv_lem (L : PeriodPair) {h : ℂ} (hh : h ∉ L.lattice)
    (hd : L.derivWeierstrassP h = 0) :
    4 * L.weierstrassP h ^ 3 - L.g₂ * L.weierstrassP h - L.g₃ = 0 := by
  linear_combination -L.derivWeierstrassP_sq h hh + L.derivWeierstrassP h * hd

private lemma abelian_heights_eq_zero_lem_30 (hF : IsAbelianHeightsExistsPred152) (L : PeriodPair) {x : ℂ}
    (hx : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0) :
    ∃ h : ℂ, h ∉ L.lattice ∧ 2 * h ∈ L.lattice ∧ L.weierstrassP h = x ∧
      ∃ y z : ℂ, 4 * y ^ 3 - L.g₂ * y - L.g₃ = 0 ∧ 4 * z ^ 3 - L.g₂ * z - L.g₃ = 0 ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have n₁ : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have n₂ : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have n₃ : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice :=
    abelian_heights_prop_lem_24 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num)
  have artin_galois_eq_lem_8338 : ∀ w ∈ L.lattice, 2 * (w / 2) ∈ L.lattice := fun w hw => by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  have m₁ := artin_galois_eq_lem_8338 _ L.ω₁_mem_lattice
  have m₂ := artin_galois_eq_lem_8338 _ L.ω₂_mem_lattice
  have m₃ := artin_galois_eq_lem_8338 _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have ne : ∀ {z w : ℂ}, z ∉ L.lattice → w ∉ L.lattice → z - w ∉ L.lattice →
      z + w ∉ L.lattice → L.weierstrassP z ≠ L.weierstrassP w :=
    fun hz hw h1 h2 h => ((hF L).2 _ hz _ hw h).elim h1 h2
  have d₁₂ := ne n₁ n₂ (abelian_heights_prop_lem_24 L (α := 1 / 2) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (abelian_heights_prop_lem_24 L (α := 1 / 2) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have h_step_hyp_1726 := ne n₁ n₃ (abelian_heights_prop_lem_24 L (α := 0) (β := -1 / 2) (by push_cast; ring)
    (by norm_num)) (abelian_heights_prop_lem_24 L (α := 1) (β := 1 / 2) (by push_cast; ring) (by norm_num))
  have d₂₃ := ne n₂ n₃ (abelian_heights_prop_lem_24 L (α := -1 / 2) (β := 0) (by push_cast; ring)
    (by norm_num)) (abelian_heights_prop_lem_24 L (α := 1 / 2) (β := 1) (by push_cast; ring) (by norm_num))
  have r₁ := abelian_heights_eq_zero_of_deriv_lem L n₁ (deriv_eq_zero_lem_140 L m₁)
  have r₂ := abelian_heights_eq_zero_of_deriv_lem L n₂ (deriv_eq_zero_lem_140 L m₂)
  have r₃ := abelian_heights_eq_zero_of_deriv_lem L n₃ (deriv_eq_zero_lem_140 L m₃)
  by_cases hx₁ : x = L.weierstrassP (L.ω₁ / 2)
  · exact ⟨_, n₁, m₁, hx₁.symm, _, _, r₂, r₃, hx₁ ▸ d₁₂, hx₁ ▸ h_step_hyp_1726, d₂₃⟩
  by_cases hx₂ : x = L.weierstrassP (L.ω₂ / 2)
  · exact ⟨_, n₂, m₂, hx₂.symm, _, _, r₁, r₃, hx₂ ▸ d₁₂.symm, hx₂ ▸ d₂₃, h_step_hyp_1726⟩
  have hx₃ : x = L.weierstrassP ((L.ω₁ + L.ω₂) / 2) := by
    by_contra hx₃
    have h' := abelian_heights_eq_zero_lem_86 hx r₂ r₃ hx₂ hx₃ d₂₃
    exact hx₁ (by linear_combination h' - abelian_heights_eq_zero_lem_86 r₁ r₂ r₃ d₁₂ h_step_hyp_1726 d₂₃)
  exact ⟨_, n₃, m₃, hx₃.symm, _, _, r₁, r₂, hx₃ ▸ h_step_hyp_1726.symm, hx₃ ▸ d₂₃.symm, d₁₂⟩

private lemma abelian_heights_mem_of_deriv_lem (hF : IsAbelianHeightsExistsPred152) (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) (h : L.derivWeierstrassP z = 0) : 2 * z ∈ L.lattice := by
  obtain ⟨w, hw, core_arithmetic_exists_lem_718, hwz, -⟩ := abelian_heights_eq_zero_lem_30 hF L (abelian_heights_eq_zero_of_deriv_lem L hz h)
  rcases (hF L).2 z hz w hw hwz.symm with h1 | h1
  · convert add_mem (add_mem h1 h1) core_arithmetic_exists_lem_718 using 1; ring
  · convert sub_mem (add_mem h1 h1) core_arithmetic_exists_lem_718 using 1; ring

private lemma abelian_heights_ne_zero_lem_312 (hF : IsAbelianHeightsExistsPred152) (L : PeriodPair) {h : ℂ}
    (hh : h ∉ L.lattice) (h2 : 2 * h ∈ L.lattice) :
    12 * L.weierstrassP h ^ 2 - L.g₂ ≠ 0 ∧ L.g₂ - 3 * L.weierstrassP h ^ 2 ≠ 0 := by
  have hr := abelian_heights_eq_zero_of_deriv_lem L hh (deriv_eq_zero_lem_140 L h2)
  obtain ⟨-, -, -, -, y, z, hy, hz, hxy, hxz, hyz⟩ := abelian_heights_eq_zero_lem_30 hF L hr
  exact abelian_heights_ne_zero_lem_136 hr hy hz hxy hxz hyz

private lemma integrable_integral_lt_of_cont_tendsto_lem {P f f' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0)
    (h_step_hyp_9128 : ContinuousOn f' (Ioo 0 a)) (hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t))
    (hlim : Tendsto f (𝓝[>] 0) atTop) :
    (∀ x ∈ Ioi (f a), 0 < P x) ∧ IntegrableOn (fun x => (√(P x))⁻¹) (Ioi (f a)) ∧
      ∫ x in Ioi (f a), (√(P x))⁻¹ = a := by
  have hcont : ContinuousOn f (Ioc 0 a) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hsub : Ioo 0 a ⊆ Ioc 0 a := Ioo_subset_Ioc_self
  have hneg : ∀ t ∈ Ioo 0 a, f' t < 0 := by
    by_contra! hcon
    obtain ⟨t₀, ht₀, h_le_hyp_8510⟩ := hcon
    have hpos : ∀ t ∈ Ioo 0 a, 0 < f' t := fun t ht => by
      by_contra! hle
      obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht ht₀ h_step_hyp_9128 ⟨hle, h_le_hyp_8510⟩
      exact hf' s hs hs0
    have hmono : StrictMonoOn f (Ioc 0 a) :=
      strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 a) hcont
        (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
        (fun t ht => hpos t (by simpa using ht))
    obtain ⟨t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ :=
      ((hlim.eventually_gt_atTop (f (a / 2))).and (Ioo_mem_nhdsGT (half_pos ha))).exists
    have : f t < f (a / 2) := hmono ⟨polynomial_rings_eq_lem_2624.1, by linarith [polynomial_rings_eq_lem_2624.2]⟩ ⟨half_pos ha, by linarith⟩ polynomial_rings_eq_lem_2624.2
    linarith
  have hanti : StrictAntiOn f (Ioc 0 a) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 a) hcont
      (fun t ht => (hf t (hsub (by simpa using ht))).hasDerivWithinAt)
      (fun t ht => hneg t (by simpa using ht))
  have h_mem_hyp_2806 : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have himage : f '' Ioo 0 a = Ioi (f a) := by
    ext x
    refine ⟨fun ⟨t, ht, hx⟩ => hx ▸ hanti (hsub ht) h_mem_hyp_2806 ht.2, fun hx => ?_⟩
    obtain ⟨s, hs1, det_eq_lem_132⟩ := ((hlim.eventually_gt_atTop x).and (Ioo_mem_nhdsGT ha)).exists
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' det_eq_lem_132.2.le
      (hcont.mono fun t ht => ⟨lt_of_lt_of_le det_eq_lem_132.1 ht.1, ht.2⟩) ⟨le_of_lt hx, hs1.le⟩
    exact ⟨t, ⟨lt_of_lt_of_le det_eq_lem_132.1 ht.1,
      lt_of_le_of_ne ht.2 fun h => by subst h; exact (ne_of_gt hx) htx.symm⟩, htx⟩
  have hderiv : ∀ t ∈ Ioo 0 a, HasDerivWithinAt f (f' t) (Ioo 0 a) t :=
    fun t ht => (hf t (hsub ht)).hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 a) := (hanti.mono hsub).injOn
  have matrix_linear_le_lem_796 : EqOn (fun t => |f' t| • (√(P (f t)))⁻¹) (fun _ => (1 : ℝ)) (Ioo 0 a) := by
    intro t ht
    dsimp only
    rw [smul_eq_mul, ← hsq t ht, Real.sqrt_sq_eq_abs, mul_inv_cancel₀ (abs_ne_zero.2 (hf' t ht))]
  refine ⟨?_, ?_, ?_⟩
  · rw [← himage]
    rintro x ⟨t, ht, rfl⟩
    rw [← hsq t ht]
    have := hf' t ht
    positivity
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact (integrableOn_const (by simp) (by simp)).congr_fun matrix_linear_le_lem_796.symm measurableSet_Ioo
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      setIntegral_congr_fun measurableSet_Ioo matrix_linear_le_lem_796]
    simp [ha.le]

private lemma abelian_heights_eq_lem_2428 {a b c : ℝ} (hcb : c < b) (hba : b < a) :
    (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) '' Ioi a = Ioo c b := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : a < x := hx
    have h1 : 0 < x - c := by linarith
    have h2 := mul_pos hk (inv_pos.2 h1)
    have h3 : (a - c) * (b - c) * (x - c)⁻¹ < b - c := by
      rw [← div_eq_mul_inv, div_lt_iff₀ h1]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hy : 0 < y - c := by linarith
    refine ⟨c + (a - c) * (b - c) * (y - c)⁻¹, ?_, ?_⟩
    · have h3 : a - c < (a - c) * (b - c) * (y - c)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hy]
        nlinarith
      exact mem_Ioi.2 (by linarith)
    · have hy' : y - c ≠ 0 := hy.ne'
      have hk' : (a - c) * (b - c) ≠ 0 := hk.ne'
      simp only [add_sub_cancel_left]
      rw [mul_inv ((a - c) * (b - c)), inv_inv, ← mul_assoc, mul_inv_cancel₀ hk', one_mul]
      ring

private lemma integrable_integral_eq_lem_16 {a b c : ℝ} (hcb : c < b) (hba : b < a)
    (hi : IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a)) :
    IntegrableOn (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioo c b) ∧
      ∫ x in Ioo c b, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ =
        ∫ x in Ioi a, (√(4 * (x - a) * (x - b) * (x - c)))⁻¹ := by
  have hk : 0 < (a - c) * (b - c) := mul_pos (by linarith) (by linarith)
  have hderiv : ∀ x ∈ Ioi a, HasDerivWithinAt (fun x => c + (a - c) * (b - c) * (x - c)⁻¹)
      ((a - c) * (b - c) * (-1 / (x - c) ^ 2)) (Ioi a) x := by
    intro x hx
    have hx0 : x - c ≠ 0 := by have : a < x := hx; linarith
    have := ((((hasDerivAt_id x).sub_const c).inv hx0).const_mul ((a - c) * (b - c))).const_add c
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun x => c + (a - c) * (b - c) * (x - c)⁻¹) (Ioi a) := by
    intro x hx y hy hxy
    have := inv_injective (mul_left_cancel₀ hk.ne' (add_left_cancel hxy))
    linarith
  have matrix_linear_exists_lem_288 : EqOn (fun x => |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| •
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (c + (a - c) * (b - c) * (x - c)⁻¹))
      (fun x => (√(4 * (x - a) * (x - b) * (x - c)))⁻¹) (Ioi a) := by
    intro x hx
    have hx0 : 0 < x - c := by have : a < x := hx; linarith
    have h1 : 4 * (c + (a - c) * (b - c) * (x - c)⁻¹ - a) *
        (c + (a - c) * (b - c) * (x - c)⁻¹ - b) * (c + (a - c) * (b - c) * (x - c)⁻¹ - c) =
        ((a - c) * (b - c) / (x - c) ^ 2) ^ 2 * (4 * (x - a) * (x - b) * (x - c)) := by
      field_simp
      ring
    have h2 : |(a - c) * (b - c) * (-1 / (x - c) ^ 2)| = (a - c) * (b - c) / (x - c) ^ 2 := by
      rw [abs_mul, abs_of_pos hk, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      ring
    have h4 : 0 < (a - c) * (b - c) / (x - c) ^ 2 := by positivity
    simp only [smul_eq_mul]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4.le, h2, mul_inv,
      mul_inv_cancel_left₀ h4.ne']
  constructor
  · rw [← abelian_heights_eq_lem_2428 hcb hba,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact hi.congr_fun matrix_linear_exists_lem_288.symm measurableSet_Ioi
  · rw [← abelian_heights_eq_lem_2428 hcb hba,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    exact setIntegral_congr_fun measurableSet_Ioi matrix_linear_exists_lem_288

theorem abelian_heights_eq_lem_2804 : IsMatrixLinearEqPred120 := by
  intro hF hrec W L Ω hL h_step_hyp_61992
  set g₂ : ℝ := W.c₄ / 12 with h_step_hyp_10514
  set g₃ : ℝ := W.c₆ / 216 with h_step_hyp_47824
  have hg₂ : L.g₂ = (g₂ : ℂ) := by rw [hL.1, WeierstrassCurve.map_c₄]; simp [h_step_hyp_10514]
  have hg₃ : L.g₃ = (g₃ : ℂ) := by rw [hL.2, WeierstrassCurve.map_c₆]; simp [h_step_hyp_47824]
  clear_value g₂ g₃
  have hconj : ∀ z ∈ L.lattice, starRingEnd ℂ z ∈ L.lattice := fun z hz => abelian_heights_mem_lem_22 hrec L
    (by rw [hg₂, Complex.conj_ofReal]) (by rw [hg₃, Complex.conj_ofReal]) hz
  have h_step_hyp_50026 : ∀ t : ℝ, L.weierstrassP t = ((L.weierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (abelian_heights_eq_lem_1280 L hconj t).symm)).symm
  have h_step_hyp_24872 : ∀ t : ℝ, L.derivWeierstrassP t = ((L.derivWeierstrassP t).re : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (by simpa using (deriv_eq_lem_268 L hconj t).symm)).symm
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ z ∈ L.lattice, ((2 * z.re : ℝ) : ℂ) ∈ L.lattice := fun z hz => by
    rw [← Complex.add_conj]; exact add_mem hz (hconj z hz)
  obtain ⟨r, hr0, h_finrank_lt_hyp_32⟩ : ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) ∈ L.lattice := by
    by_contra hno
    push Not at hno
    have h1 : L.ω₁.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (core_arithmetic_eq_of_has_deriv_lem_2 _ L.ω₁_mem_lattice)
    have h2 : L.ω₂.re = 0 := by
      by_contra h; exact hno _ (mul_ne_zero two_ne_zero h) (core_arithmetic_eq_of_has_deriv_lem_2 _ L.ω₂_mem_lattice)
    have hp := LinearIndependent.pair_iff.1 L.indep
    obtain ⟨ha, hb⟩ := hp L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp [Complex.real_smul, h1, h2]
      ring)
    have hω : L.ω₁ = 0 := Complex.ext h1 (by simpa using hb)
    have := (hp 1 0 (by simp [hω])).1
    norm_num at this
  have h_ne_zero_hyp_572 : Ω ≠ 0 := by
    rintro rfl; obtain ⟨n, hn⟩ := (h_step_hyp_61992 r).1 h_finrank_lt_hyp_32; exact hr0 (by simpa using hn)
  have h_abs_lt_hyp_22 : 0 < |Ω| := abs_pos.2 h_ne_zero_hyp_572
  have h_abs_mem_hyp_10 : ((|Ω| : ℝ) : ℂ) ∈ L.lattice := by
    refine (h_step_hyp_61992 _).2 ?_
    rcases abs_choice Ω with h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨-1, by rw [h]; simp⟩
  have hnot : ∀ t : ℝ, 0 < t → t < |Ω| → (t : ℂ) ∉ L.lattice := by
    intro t h0 h1 hmem
    obtain ⟨n, rfl⟩ := (h_step_hyp_61992 t).1 hmem
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h0
    have h_eq_hyp_8490 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have : |(n : ℝ) * Ω| = |(n : ℝ)| * |Ω| := abs_mul _ _
    rw [abs_of_pos h0] at this
    nlinarith
  set a : ℝ := |Ω| / 2 with h_step_hyp_44200
  have ha : 0 < a := by positivity
  have h_mem_hyp_1952 : ∀ t ∈ Ioc 0 a, (t : ℂ) ∉ L.lattice := fun t ht => hnot t ht.1 (by linarith [ht.2])
  set P : ℝ → ℝ := fun x => 4 * x ^ 3 - g₂ * x - g₃ with h_step_hyp_50862
  set f : ℝ → ℝ := fun t => (L.weierstrassP t).re with h_step_hyp_24744
  set f' : ℝ → ℝ := fun t => (L.derivWeierstrassP t).re with h_step_hyp_57032
  have h_has_deriv_hyp_12 : ∀ z ∉ L.lattice, HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z :=
    fun z hz => by simpa using (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  have hf : ∀ t ∈ Ioc 0 a, HasDerivAt f (f' t) t := fun t ht =>
    (h_has_deriv_hyp_12 _ (h_mem_hyp_1952 t ht)).real_of_complex
  have h_step_hyp_27356 : ∀ t : ℝ, (t : ℂ) ∉ L.lattice → f' t ^ 2 = P (f t) := by
    intro t ht
    have h := L.derivWeierstrassP_sq _ ht
    rw [h_step_hyp_50026 t, h_step_hyp_24872 t, hg₂, hg₃] at h; exact_mod_cast h
  have hsq : ∀ t ∈ Ioo 0 a, f' t ^ 2 = P (f t) := fun t ht =>
    h_step_hyp_27356 t (h_mem_hyp_1952 t (Ioo_subset_Ioc_self ht))
  have hf' : ∀ t ∈ Ioo 0 a, f' t ≠ 0 := by
    intro t ht h0
    have hz : L.derivWeierstrassP t = 0 := by rw [h_step_hyp_24872 t]; simpa [h_step_hyp_57032] using h0
    have h2 := abelian_heights_mem_of_deriv_lem hF L (h_mem_hyp_1952 t (Ioo_subset_Ioc_self ht)) hz
    exact hnot (2 * t) (by linarith [ht.1]) (by linarith [ht.2]) (by push_cast; exact h2)
  have h_step_hyp_9128 : ContinuousOn f' (Ioo 0 a) := by
    have hc : ContinuousOn L.derivWeierstrassP L.latticeᶜ :=
      L.differentiableOn_derivWeierstrassP.continuousOn
    exact Complex.continuous_re.comp_continuousOn (hc.comp Complex.continuous_ofReal.continuousOn
      fun t ht => h_mem_hyp_1952 t (Ioo_subset_Ioc_self ht))
  have hlim : Tendsto f (𝓝[>] 0) atTop := by
    have hE : ∀ t : ℝ, t ≠ 0 → f t = (L.weierstrassPExcept 0 t).re + (t⁻¹) ^ 2 := by
      intro t ht
      have h := L.weierstrassPExcept_add ⟨0, zero_mem _⟩ (t : ℂ)
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero] at h
      simp only [h_step_hyp_24744, ← h]
      simp [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    have hc : Tendsto (fun t : ℝ => (L.weierstrassPExcept 0 t).re) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (L.weierstrassPExcept 0) ((0 : ℝ) : ℂ) := by
        simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt
      have h2 := (Complex.continuous_re.continuousAt.comp
        (h1.comp Complex.continuous_ofReal.continuousAt)).tendsto
      simp only [Function.comp_def, Complex.ofReal_zero, weierstrassPExcept_zero,
        Complex.zero_re] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hi : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
    refine (hc.add_atTop hi).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hE t (ne_of_gt ht)).symm
  obtain ⟨hpos, hint, heq⟩ := integrable_integral_lt_of_cont_tendsto_lem ha hf hf' h_step_hyp_9128 hsq hlim
  set e : ℝ := f a with h_step_hyp_48986
  have matrix_linear_eq_lem_2406 : 2 * (a : ℂ) ∈ L.lattice := by
    convert h_abs_mem_hyp_10 using 1; simp only [h_step_hyp_44200]; push_cast; ring
  have h_lt_hyp_154 : (a : ℂ) ∉ L.lattice := h_mem_hyp_1952 a ⟨ha, le_rfl⟩
  have hPe : P e = 0 := by
    have h := h_step_hyp_27356 a h_lt_hyp_154
    rw [show f' a = 0 by simp [h_step_hyp_57032, deriv_eq_zero_lem_140 L matrix_linear_eq_lem_2406]] at h; linarith
  have coeff_ne_zero_of_val_lem := abelian_heights_ne_zero_lem_312 hF L h_lt_hyp_154 matrix_linear_eq_lem_2406
  rw [h_step_hyp_50026 a, hg₂] at coeff_ne_zero_of_val_lem
  have hne1 : 12 * e ^ 2 - g₂ ≠ 0 := by
    intro h; apply coeff_ne_zero_of_val_lem.1; simp only [h_step_hyp_48986, h_step_hyp_24744] at h ⊢; exact_mod_cast h
  have hne2 : g₂ - 3 * e ^ 2 ≠ 0 := by
    intro h; apply coeff_ne_zero_of_val_lem.2; simp only [h_step_hyp_48986, h_step_hyp_24744] at h ⊢; exact_mod_cast h
  have h_step_hyp_40518 : g₃ = 4 * e ^ 3 - g₂ * e := by simp only [h_step_hyp_50862] at hPe; linarith
  have hΔ : W.Δ = (g₂ - 3 * e ^ 2) * (12 * e ^ 2 - g₂) ^ 2 := by
    have hc := W.c_relation
    rw [show W.c₄ = 12 * g₂ by rw [h_step_hyp_10514]; ring, show W.c₆ = 216 * g₃ by rw [h_step_hyp_47824]; ring,
      h_step_hyp_40518] at hc
    linear_combination (1 / 1728 : ℝ) * hc
  have htwo : ∀ x, twoCubic W x = P (x + W.b₂ / 12) := by
    intro x
    simp only [twoCubic, h_step_hyp_50862, h_step_hyp_10514, h_step_hyp_47824, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  have hshift : IsAbsIntegralLtPred W = 2 * ∫ y in {y | 0 < P y}, (√(P y))⁻¹ := by
    rw [IsAbsIntegralLtPred]
    congr 1
    simp_rw [htwo]
    exact (measurePreserving_add_right volume (W.b₂ / 12)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun y => (√(P y))⁻¹) {y | 0 < P y}
  rw [hshift]
  rcases lt_or_gt_of_ne hne2 with hneg | h_step_hyp_21162
  · have hS : {y | 0 < P y} = Ioi e := by
      ext y
      have hQ : 0 < 4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂ := by nlinarith [sq_nonneg (2 * y + e)]
      have hfac : P y = (y - e) * (4 * y ^ 2 + 4 * e * y + 4 * e ^ 2 - g₂) := by
        simp only [h_step_hyp_50862]; rw [h_step_hyp_40518]; ring
      simp only [mem_ofPred_eq, mem_Ioi, hfac]
      rw [mul_pos_iff_of_pos_right hQ, sub_pos]
    have h_lt_hyp_978 : ¬ 0 < W.Δ := by
      rw [hΔ]; exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
    rw [hS, heq, h_step_hyp_44200]; simp only [h_lt_hyp_978, ↓reduceIte]; ring
  · set s : ℝ := √(g₂ - 3 * e ^ 2) with h_step_hyp_2560
    have hs : 0 < s := Real.sqrt_pos.2 h_step_hyp_21162
    have det_eq_lem_132 : s ^ 2 = g₂ - 3 * e ^ 2 := Real.sq_sqrt h_step_hyp_21162.le
    set b : ℝ := -e / 2 + s / 2 with h_step_hyp_54758
    set c : ℝ := -e / 2 - s / 2 with h_step_hyp_53444
    have hfac : ∀ y, P y = 4 * (y - e) * (y - b) * (y - c) := by
      intro y; simp only [h_step_hyp_50862, h_step_hyp_54758, h_step_hyp_53444]; rw [h_step_hyp_40518]; linear_combination (y - e) * det_eq_lem_132
    have hcb : c < b := by simp only [h_step_hyp_54758, h_step_hyp_53444]; linarith
    have hbe : b < e := by
      rcases lt_or_ge b e with h | h
      · exact h
      · exfalso
        rcases h.lt_or_eq with h' | h'
        · have := hpos b h'; rw [hfac] at this; simp at this
        · apply hne1
          have : 12 * e ^ 2 - g₂ = 4 * (e - b) * (e - c) := by
            simp only [h_step_hyp_54758, h_step_hyp_53444]; linear_combination det_eq_lem_132
          rw [this, h']; ring
    have hS : {y | 0 < P y} = Ioo c b ∪ Ioi e := by
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, hfac]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        rcases le_or_gt y c with h1 | h1
        · have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 (h1.trans hcb.le)))
            (sub_nonneg.2 h1)
          nlinarith
        · have h2 := hn.1 h1
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 hn.2) (sub_nonneg.2 h2))
            (sub_nonneg.2 h1.le)
          nlinarith
      · rintro (⟨h1, h2⟩ | h)
        · have := mul_pos (mul_pos (sub_pos.2 (h2.trans hbe)) (sub_pos.2 h2)) (sub_pos.2 h1)
          nlinarith
        · have := mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 (hbe.trans h)))
            (sub_pos.2 ((hcb.trans hbe).trans h))
          nlinarith
    have h_eq_hyp_9734 : (fun y => (√(P y))⁻¹) = fun y => (√(4 * (y - e) * (y - b) * (y - c)))⁻¹ :=
      funext fun y => by rw [hfac]
    rw [h_eq_hyp_9734] at hint heq
    obtain ⟨h_integrable_hyp_38, heq2⟩ := integrable_integral_eq_lem_16 hcb hbe hint
    have h_lt_hyp_2000 : 0 < W.Δ := by
      rw [hΔ]; exact mul_pos h_step_hyp_21162 (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne1).symm)
    rw [hS, h_eq_hyp_9734, setIntegral_union _ measurableSet_Ioi h_integrable_hyp_38 hint, heq2, heq, h_step_hyp_44200]
    · simp only [h_lt_hyp_2000, ↓reduceIte]; ring
    · exact Set.disjoint_left.2 fun y hy hy' => by
        simp only [mem_Ioo, mem_Ioi] at hy hy'; linarith [hy.2]

end Corollaries
