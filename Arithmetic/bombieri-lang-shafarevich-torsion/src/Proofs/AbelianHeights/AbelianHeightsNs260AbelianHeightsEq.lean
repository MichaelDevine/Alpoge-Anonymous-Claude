import Mathlib
import Proofs.AbelianHeights.UAbelianHeights652

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260

open Filter Topology

noncomputable section


theorem abelian_heights_eq_lem_2510 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem analytic_eventually_lem {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem abelian_heights_eventually_of_analytic_lem {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_step_hyp_38824 : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) h_step_hyp_38824
  · exact h

theorem abs_eq_zero_of_analytic_lem {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_step_hyp_38824 : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := abelian_heights_eventually_of_analytic_lem hc hF hp h_step_hyp_38824 hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_eq_hyp_194
  by_contra coeff_ne_zero_of_val_lem
  exact hz coeff_ne_zero_of_val_lem h_eq_hyp_194.2

theorem abelian_heights_eq_of_diff_lem (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem abelian_heights_eq_lem_1366 (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem abelian_heights_eq_lem_2896 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem deriv_eq_lem_304 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem abelian_heights_eq_lem_2830 (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with h_step_hyp_50890
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases h_eq_hyp_7570 : u = z
      · subst h_eq_hyp_7570; simp [h_step_hyp_50890, hz]
      · have h_log_le_hyp_706 : u ∉ L.lattice := fun h => hu ⟨h, h_eq_hyp_7570⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr h_eq_hyp_7570
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [abelian_heights_eq_lem_1366 L hz u]
          field_simp
          ring
        simp only [h_step_hyp_50890, h_log_le_hyp_706, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [h_step_hyp_50890, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [h_step_hyp_50890, hmem, abelian_heights_eq_lem_2896 L z hl]
  have h1 := abelian_heights_eq_of_diff_lem L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [h_step_hyp_50890, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem abelian_heights_ne_lem_16 (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem abelian_heights_eventually_lem (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem abelian_heights_exists_lem_104 (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply abelian_heights_ne_lem_16 L (analyticAt_const (v := a))
  filter_upwards [abelian_heights_eventually_lem L] with z hz
  exact h z hz

theorem deriv_exists_lem_28 (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := analytic_eventually_lem (abelian_heights_eq_lem_2510 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, coeff_ne_zero_of_val_lem⟩ := abelian_heights_exists_lem_104 L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact coeff_ne_zero_of_val_lem (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem has_deriv_deriv_prop_lem_6 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem deriv_eq_lem_698 (L : PeriodPair) {v : ℂ} (core_arithmetic_eq_lem_15176 : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds core_arithmetic_eq_lem_15176] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem has_deriv_deriv_prop_lem_14 (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
    have hD := (L.analyticOnNhd_derivWeierstrassP v core_arithmetic_eq_lem_15176).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := has_deriv_deriv_prop_lem_6 L core_arithmetic_eq_lem_15176
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (deriv_eq_lem_698 L core_arithmetic_eq_lem_15176))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero coeff_ne_zero_of_val_lem)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := deriv_exists_lem_28 L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := analytic_eventually_lem (abelian_heights_eq_lem_2510 L)
  have hiso := abelian_heights_eventually_of_analytic_lem hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v core_arithmetic_eq_lem_15176 h_step_hyp_49218
    rw [key v h_step_hyp_49218 core_arithmetic_eq_lem_15176, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.symm))
  exact sub_eq_zero.mp this

theorem abs_ne_of_cont_lem {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem abelian_heights_eq_lem_1994 {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using analytic_eventually_lem h

theorem abelian_heights_iff_lem_172 {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem abelian_heights_iff_lem_156 (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem abelian_heights_ne_zero_lem_300 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem matrix_linear_eq_zero_lem_646 (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem abelian_heights_ne_of_deriv_lem (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have h_eventually_hyp_212 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at h_eventually_hyp_212
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination h_eventually_hyp_212 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := analytic_eventually_lem (abelian_heights_eq_lem_2510 L)
  have hVopen : IsOpen V := by
    have h_step_hyp_37896 := abs_ne_of_cont_lem hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := abs_ne_of_cont_lem h_step_hyp_37896 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, h_step_hyp_40202⟩ := deriv_exists_lem_28 L
    obtain ⟨p2, hp2, h_lt_hyp_1748⟩ := abelian_heights_exists_lem_104 L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := abs_eq_zero_of_analytic_lem hc L.analyticOnNhd_derivWeierstrassP hp1 h_step_hyp_40202
    have c2 := abs_eq_zero_of_analytic_lem hc hA2 hp2 (sub_ne_zero.mpr h_lt_hyp_1748)
    refine ((abelian_heights_eq_lem_2510 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases h_mem_hyp_3538 : z ∈ L.lattice
    · exact Or.inl h_mem_hyp_3538
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨h_mem_hyp_3538, hD0⟩
      · right
        refine ⟨h_mem_hyp_3538, ?_⟩
        by_contra hPa
        exact hz ⟨h_mem_hyp_3538, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have h_step_hyp_56050 : IsPreconnected V := abelian_heights_eq_lem_1994 hVc
  obtain ⟨p, hp⟩ := abelian_heights_iff_lem_172 hVc
  have h_mem_hyp_3642 : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((abelian_heights_iff_lem_156 L hl).mp e), ?_, ?_⟩
    · rw [deriv_eq_lem_304 L z hl]; exact hz.2.1
    · rw [abelian_heights_eq_lem_2896 L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have h_mem_hyp_4210 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [abelian_heights_eq_lem_2896 L z hl, deriv_eq_lem_304 L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have diff_deriv_eq_lem_12 : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero coeff_ne_zero_of_val_lem
    have h1 := (has_deriv_deriv_prop_lem_14 L hz.1).div (((has_deriv_deriv_prop_lem_6 L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have h_step_hyp_52662 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero coeff_ne_zero_of_val_lem)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((diff_deriv_eq_lem_12 z hz).inv h_step_hyp_52662).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have h_diff_on_diff_hyp_16 : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have witt_subspace_eq_zero_lem_174 : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := h_mem_hyp_3642 p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero h_step_hyp_56050 h_diff_on_diff_hyp_16 witt_subspace_eq_zero_lem_174 hp1 hp
    simp only [h_mem_hyp_4210 p L.ω₁ L.ω₁_mem_lattice] at e
    exact abelian_heights_ne_zero_lem_300 L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have h_eq_hyp_7538 : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (diff_deriv_eq_lem_12 z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have coeff_ne_zero_of_val_lem : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((h_eq_hyp_7538 z hz).sub_const s).div ((h_eq_hyp_7538 z hz).add_const s) coeff_ne_zero_of_val_lem).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have h_diff_on_diff_hyp_16 : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have witt_subspace_eq_zero_lem_174 : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have matrix_linear_eq_lem_8968 : p + l ∈ V := h_mem_hyp_3642 p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero h_step_hyp_56050 h_diff_on_diff_hyp_16 witt_subspace_eq_zero_lem_174 matrix_linear_eq_lem_8968 hp
      simp only [h_mem_hyp_4210 p l hl] at e
      have polynomial_rings_eq_lem_1442 : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have matrix_linear_eq_lem_9940 : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp matrix_linear_eq_lem_9940 with matrix_linear_eq_lem_662 | matrix_linear_eq_lem_662
      · exact absurd matrix_linear_eq_lem_662 (mul_ne_zero polynomial_rings_eq_lem_1442 (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp matrix_linear_eq_lem_662
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨polynomial_rings_not_lem_24, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (polynomial_rings_not_lem_24 : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have matrix_linear_eq_lem_8308 : -(2 * s) * ((polynomial_rings_not_lem_24 : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (polynomial_rings_not_lem_24 : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp matrix_linear_eq_lem_8308).resolve_left h2s
    obtain ⟨_, h_step_hyp_50006⟩ := matrix_linear_eq_zero_lem_646 L hrel
    have core_arithmetic_eq_lem_18972 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, h_step_hyp_50006]; simp
    rcases mul_eq_zero.mp core_arithmetic_eq_lem_18972 with h_eq_hyp_5750 | h_eq_hyp_5750
    · exact h2s h_eq_hyp_5750
    · exact abelian_heights_ne_zero_lem_300 L h_eq_hyp_5750

theorem abelian_heights_prop_lem_518 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c).toAffine.Nonsingular (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c z) (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have h_eventually_hyp_212 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122]
    linear_combination (1 / 4) * h_eventually_hyp_212
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := abelian_heights_ne_of_deriv_lem L hz hd
      intro e
      apply hns
      simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122] at e
      linear_combination e

theorem abelian_heights_eq_lem_126 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z = .some _ _ (abelian_heights_prop_lem_518 L c hz) := by
  unfold AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532
  rw [dif_pos ⟨hz, abelian_heights_prop_lem_518 L c hz⟩]

theorem abelian_heights_eq_zero_lem_192 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z = 0 := by
  unfold AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532
  rw [dif_neg (fun h => h.1 hz)]

theorem abelian_heights_eq_lem_46 (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [abelian_heights_eq_lem_1366 L (Submodule.zero_mem _) z]
  simp

theorem deriv_eq_lem_624 (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem has_deriv_deriv_eq_lem_20 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (has_deriv_deriv_prop_lem_6 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem has_deriv_deriv_eq_lem_18 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (has_deriv_deriv_prop_lem_14 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def absDef_144 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def derivAbsDef_4 (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem abs_mem_lem_26 (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((abelian_heights_eq_lem_2510 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem abs_prop_lem_16 (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem abs_prop_lem_64 (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((abelian_heights_eq_lem_2510 L).union (abs_mem_lem_26 L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem abelian_heights_eq_lem_2316 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem deriv_eq_lem_800 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem cont_abs_eq_lem_8 (L : PeriodPair) (w : ℂ) : IsOpen (absDef_144 L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (abelian_heights_eq_lem_2316 L hz.2).continuousAt).continuousWithinAt
  have := abs_ne_of_cont_lem (abs_prop_lem_16 L w) hF 0
  convert this using 1
  ext z
  simp [absDef_144, sub_eq_zero, and_assoc]

theorem abelian_heights_prop_lem_556 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (absDef_144 L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    abelian_heights_eq_lem_1994 (abs_prop_lem_64 L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (abelian_heights_eq_lem_2316 L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply abelian_heights_ne_lem_16 L (abelian_heights_eq_lem_2316 L hw0)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [abelian_heights_eventually_lem L, mem_nhdsWithin_of_mem_nhds matrix_linear_eq_of_mvpoly_poly_lem_12] with t core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
    exact sub_eq_zero.mp (hcon t ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := abs_eq_zero_of_analytic_lem hpc hA hp hpne
  refine ((abs_prop_lem_64 L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem abelian_heights_prop_lem_446 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[absDef_144 L w] (0:ℂ)).NeBot := by
  have hd : Dense (absDef_144 L w) := by simpa using (abelian_heights_prop_lem_556 L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem submodule_has_deriv_ne_lem (L : PeriodPair) (w : ℂ) : 𝓝[absDef_144 L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem has_deriv_prop_lem_8 (L : PeriodPair) {w z : ℂ} (hz : z ∈ absDef_144 L w) :
    HasDerivAt (derivAbsDef_4 L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) coeff_ne_zero_of_val_lem
  have h1 := ((has_deriv_deriv_prop_lem_14 L hz.1).sub (has_deriv_deriv_eq_lem_18 L hz.2.1)).div
    (((has_deriv_deriv_prop_lem_6 L hz.1).sub (has_deriv_deriv_eq_lem_20 L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem deriv_eq_lem_142 (L : PeriodPair) {w z : ℂ} (hz : z ∈ absDef_144 L w) :
    2 * derivAbsDef_4 L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold derivAbsDef_4
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero coeff_ne_zero_of_val_lem)

theorem abelian_heights_ne_zero_lem_338 (z m q r p2 d2 CoreArithmeticNs2170 CombinatoricsGraphNs140 : ℂ) (h_step_hyp_21172 : z ≠ 0) (coeff_ne_zero_of_val_lem : CoreArithmeticNs2170 - p2 ≠ 0)
    (hPz : CoreArithmeticNs2170 = q + 1 / z ^ 2) (hDz : CombinatoricsGraphNs140 = r - 2 / z ^ 3) (hl : 2 * m * (CoreArithmeticNs2170 - p2) = CombinatoricsGraphNs140 - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * CoreArithmeticNs2170 = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 h_step_hyp_21172)]
  have val_fld_3162 : z ^ 3 * CombinatoricsGraphNs140 = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 h_step_hyp_21172)]
  have h_step_hyp_45606 : 1 + z ^ 2 * (q - p2) = z ^ 2 * (CoreArithmeticNs2170 - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [h_step_hyp_45606]; exact mul_ne_zero (pow_ne_zero 2 h_step_hyp_21172) coeff_ne_zero_of_val_lem
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * val_fld_3162
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero h_step_hyp_21172 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem abelian_heights_eq_lem_798 (c z m q r p2 d2 CoreArithmeticNs2170 CombinatoricsGraphNs140 : ℂ) (h_step_hyp_21172 : z ≠ 0) (coeff_ne_zero_of_val_lem : CoreArithmeticNs2170 - p2 ≠ 0)
    (hPz : CoreArithmeticNs2170 = q + 1 / z ^ 2) (hDz : CombinatoricsGraphNs140 = r - 2 / z ^ 3) (hl : 2 * m * (CoreArithmeticNs2170 - p2) = CombinatoricsGraphNs140 - d2) :
    m ^ 2 - c - (CoreArithmeticNs2170 - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := abelian_heights_ne_zero_lem_338 z m q r p2 d2 CoreArithmeticNs2170 CombinatoricsGraphNs140 h_step_hyp_21172 coeff_ne_zero_of_val_lem hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem abelian_heights_eq_lem_2648 (c z m q r p2 d2 CoreArithmeticNs2170 CombinatoricsGraphNs140 PolynomialRingsNs922 : ℂ) (h_step_hyp_21172 : z ≠ 0) (coeff_ne_zero_of_val_lem : CoreArithmeticNs2170 - p2 ≠ 0)
    (hPz : CoreArithmeticNs2170 = q + 1 / z ^ 2) (hDz : CombinatoricsGraphNs140 = r - 2 / z ^ 3) (hl : 2 * m * (CoreArithmeticNs2170 - p2) = CombinatoricsGraphNs140 - d2) :
    -(CombinatoricsGraphNs140 / 2 + m * ((PolynomialRingsNs922 - c / 3) - (CoreArithmeticNs2170 - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (PolynomialRingsNs922 - q) -
        ((PolynomialRingsNs922 - p2) / z + z * (PolynomialRingsNs922 - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := abelian_heights_ne_zero_lem_338 z m q r p2 d2 CoreArithmeticNs2170 CombinatoricsGraphNs140 h_step_hyp_21172 coeff_ne_zero_of_val_lem hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem tendsto_prop_of_cont_lem {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem cont_deriv_eq_lem_10 (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have matrix_linear_eq_lem_12664 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_le_hyp_12520 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (abelian_heights_eq_lem_2316 L hw0).continuousAt
  have h_step_hyp_3686 := (deriv_eq_lem_800 L hw0).continuousAt
  have h_ne_zero_hyp_1164 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul h_le_hyp_12520).div_const 2).add matrix_linear_eq_lem_12664).sub
    ((continuousAt_id.mul h_step_hyp_3686).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (matrix_linear_eq_lem_12664.sub hPc))) h_ne_zero_hyp_1164

theorem abelian_heights_mem_lem_52 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ absDef_144 L w, derivAbsDef_4 L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => derivAbsDef_4 L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_mem_hyp_2866 : ∀ z ∈ absDef_144 L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((has_deriv_prop_lem_8 L hz).fun_pow 2).sub_const c).sub
      ((has_deriv_deriv_prop_lem_6 L hz.1).sub_const (c / 3))).sub
        ((has_deriv_deriv_eq_lem_20 L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := deriv_eq_lem_142 L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (cont_abs_eq_lem_8 L w).exists_is_const_of_deriv_eq_zero
    (abelian_heights_eq_lem_1994 (abelian_heights_prop_lem_556 L hw))
    (fun z hz => (h_mem_hyp_2866 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_mem_hyp_2866 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have matrix_linear_eq_lem_12664 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (abelian_heights_eq_lem_2316 L hw0).continuousAt
  obtain ⟨nu, h_eq_hyp_2426⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_cont_hyp_134 : ContinuousAt nu 0 := by rw [h_eq_hyp_2426]; exact cont_deriv_eq_lem_10 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_closed_hyp_24 : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul h_cont_hyp_134).add ((continuousAt_id.pow 2).mul (h_cont_hyp_134.pow 2))).sub
      continuousAt_const).sub (matrix_linear_eq_lem_12664.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have h_step_hyp_4904 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, h_eq_hyp_2426]
    simp
    try ring
  have h_step_hyp_42726 : ∀ z ∈ absDef_144 L w, X z = E z := by
    intro z hz
    have h_step_hyp_21172 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, h_eq_hyp_2426]
    exact abelian_heights_eq_lem_798 c z (derivAbsDef_4 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) h_step_hyp_21172
      (sub_ne_zero.mpr hz.2.2) (abelian_heights_eq_lem_46 L z) (deriv_eq_lem_624 L z) (deriv_eq_lem_142 L hz)
  have := abelian_heights_prop_lem_446 L hw
  have h1 : Tendsto E (𝓝[absDef_144 L w] 0) (𝓝 (E 0)) := tendsto_prop_of_cont_lem h_closed_hyp_24
  have h2 : Tendsto E (𝓝[absDef_144 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_step_hyp_42726 z hz, hK z hz])
  have h_step_hyp_18030 : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, h_step_hyp_4904]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans h_step_hyp_18030

theorem deriv_mem_lem_54 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ absDef_144 L w, -(PeriodPair.derivWeierstrassP L z / 2 + derivAbsDef_4 L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      derivAbsDef_4 L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have h_tot_deg_le_hyp_96 : ∀ z ∈ absDef_144 L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((has_deriv_deriv_prop_lem_14 L hz.1).div_const 2).add ((has_deriv_prop_lem_8 L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((has_deriv_deriv_prop_lem_6 L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := deriv_eq_lem_142 L hz
    have h_step_hyp_14060 := abelian_heights_mem_lem_52 L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) coeff_ne_zero_of_val_lem)
    linear_combination (-(2 * derivAbsDef_4 L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * h_step_hyp_14060
  obtain ⟨K, hK⟩ := (cont_abs_eq_lem_8 L w).exists_is_const_of_deriv_eq_zero
    (abelian_heights_eq_lem_1994 (abelian_heights_prop_lem_556 L hw))
    (fun z hz => (h_tot_deg_le_hyp_96 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_tot_deg_le_hyp_96 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have matrix_linear_eq_lem_12664 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_le_hyp_12520 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (abelian_heights_eq_lem_2316 L hw0).continuousAt
  have h_step_hyp_3686 := (deriv_eq_lem_800 L hw0).continuousAt
  obtain ⟨nu, h_eq_hyp_2426⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_cont_hyp_134 : ContinuousAt nu 0 := by rw [h_eq_hyp_2426]; exact cont_deriv_eq_lem_10 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have h_step_hyp_43178 : ∀ z ∈ absDef_144 L w, Y z = E z := by
    intro z hz
    have h_step_hyp_21172 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, h_eq_hyp_2426]
    exact abelian_heights_eq_lem_2648 c z (derivAbsDef_4 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) h_step_hyp_21172
      (sub_ne_zero.mpr hz.2.2) (abelian_heights_eq_lem_46 L z) (deriv_eq_lem_624 L z) (deriv_eq_lem_142 L hz)
  have := abelian_heights_prop_lem_446 L hw
  have hg0 := has_deriv_deriv_eq_lem_20 L (w := w) (z := 0) hw0
  have polynomial_rings_eq_lem_5442 := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[absDef_144 L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := polynomial_rings_eq_lem_5442.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (submodule_has_deriv_ne_lem L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[absDef_144 L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have matrix_linear_mem_lem_514 := tendsto_prop_of_cont_lem (s := absDef_144 L w) matrix_linear_eq_lem_12664
  have submoduleDef_244 := tendsto_prop_of_cont_lem (s := absDef_144 L w) h_le_hyp_12520
  have polynomial_rings_iff_lem_474 := tendsto_prop_of_cont_lem (s := absDef_144 L w) hPc
  have coreArithmeticDef_2268 := tendsto_prop_of_cont_lem (s := absDef_144 L w) h_step_hyp_3686
  have mkPlacedTensor := tendsto_prop_of_cont_lem (s := absDef_144 L w) h_cont_hyp_134
  have convexMeasureDef_648 : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[absDef_144 L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have h_eq_hyp_8840 := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (matrix_linear_mem_lem_514.sub polynomial_rings_iff_lem_474))
  have h_ne_zero_hyp_1164 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((submoduleDef_244.div_const 2).add ((tid.mul mkPlacedTensor).mul (convexMeasureDef_648.sub matrix_linear_mem_lem_514))).sub
    (((hS.add ((tid.mul (convexMeasureDef_648.sub matrix_linear_mem_lem_514)).mul (matrix_linear_mem_lem_514.sub polynomial_rings_iff_lem_474))).add ((submoduleDef_244.sub coreArithmeticDef_2268).div_const 2)).div
      h_eq_hyp_8840 h_ne_zero_hyp_1164))).neg
  have h2 : Tendsto E (𝓝[absDef_144 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_step_hyp_43178 z hz, hK z hz])
  rw [hE] at h2
  have core_arithmetic_eq_lem_15176 := tendsto_nhds_unique h2 hlim
  have h_step_hyp_18030 : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [core_arithmetic_eq_lem_15176]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans h_step_hyp_18030

theorem abelian_heights_exists_lem_58 {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := abelian_heights_iff_lem_172 (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem abelian_heights_eq_lem_1560 {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem abelian_heights_eq_lem_664 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ absDef_144 L w) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z + AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) (w - z) =
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) w := by
  have hX := abelian_heights_mem_lem_52 L c hw z hz
  have hY := deriv_mem_lem_54 L c hw z hz
  rw [abelian_heights_eq_lem_126 L c hz.1, abelian_heights_eq_lem_126 L c hz.2.1, abelian_heights_eq_lem_126 L c hw]
  have coeff_ne_zero_of_val_lem : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c z ≠ AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c (w - z) := by
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238]
    intro e
    exact coeff_ne_zero_of_val_lem (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have polynomial_rings_eq_lem_5442 : (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c).toAffine.slope (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c z) (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c (w - z))
      (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L z) (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L (w - z)) = derivAbsDef_4 L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c z - AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold derivAbsDef_4
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero coeff_ne_zero_of_val_lem)]
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [polynomial_rings_eq_lem_5442]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652,
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122]
    linear_combination hY - derivAbsDef_4 L w z * hX

theorem abelian_heights_eq_lem_1118 (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) (z + l) =
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_192 L c hz, abelian_heights_eq_zero_lem_192 L c (L.lattice.add_mem hz hl)]
  · have h_log_height_finrank_le_hyp : z + l ∉ L.lattice := fun h => hz ((abelian_heights_iff_lem_156 L hl).mp h)
    rw [abelian_heights_eq_lem_126 L c hz, abelian_heights_eq_lem_126 L c h_log_height_finrank_le_hyp]
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122, abelian_heights_eq_lem_2896 L z hl, deriv_eq_lem_304 L z hl]

theorem abelian_heights_eq_lem_866 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) (-z) =
      -AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [abelian_heights_eq_lem_126 L c hnz, abelian_heights_eq_lem_126 L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122,
    WeierstrassCurve.Affine.negY, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem abelian_heights_eq_lem_3196 (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z + AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) (w - z) =
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_192 L c hz, zero_add, sub_eq_add_neg, abelian_heights_eq_lem_1118 L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_192 L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, abelian_heights_eq_lem_1118 L c w (L.lattice.neg_mem hwz)]
  have WittSubspaceNs1172 := abelian_heights_prop_lem_556 L hwz
  have h_abs_mem_hyp_14 : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((abelian_heights_eq_lem_2510 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have h_abs_mem_hyp_2 : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := abelian_heights_exists_lem_104 L (PeriodPair.weierstrassP L z)
    exact abs_eq_zero_of_analytic_lem (analytic_eventually_lem (abelian_heights_eq_lem_2510 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have CoreArithmeticNs626 : {t : ℂ | z + t ∈ (absDef_144 L w)ᶜ}.Countable := by
    refine ((abelian_heights_prop_lem_556 L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := abelian_heights_exists_lem_58
    (((WittSubspaceNs1172.union (abelian_heights_eq_lem_2510 L)).union (h_abs_mem_hyp_14.union h_abs_mem_hyp_2)).union CoreArithmeticNs626)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := abelian_heights_eq_lem_664 L c hwz h1
  have g2 : z ∈ absDef_144 L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have coreArithmeticDef_2204 := abelian_heights_eq_lem_664 L c hw h5
  have artin_galois_eq_lem_10278 := abelian_heights_eq_lem_664 L c h3 g2
  rw [show z + t - z = t by ring] at artin_galois_eq_lem_10278
  rw [show w - (z + t) = w - z - t by ring] at coreArithmeticDef_2204
  rw [← g1, ← add_assoc, artin_galois_eq_lem_10278, coreArithmeticDef_2204]

theorem abelian_heights_eq_lem_1754 (L : PeriodPair) (c a b : ℂ) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) (a + b) =
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) a + AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [abelian_heights_eq_zero_lem_192 L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [abelian_heights_eq_zero_lem_192 L c ha, abelian_heights_eq_zero_lem_192 L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, abelian_heights_eq_lem_1118 L c (-a) hab,     abelian_heights_eq_lem_866 L c ha, add_neg_cancel]
  · have := abelian_heights_eq_lem_3196 L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem abelian_heights_iff_lem_162 (L : PeriodPair) (c z : ℂ) :
    AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, abelian_heights_eq_zero_lem_192 L c⟩
  by_contra hz
  rw [abelian_heights_eq_lem_126 L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem surj_prop_lem_56 (L : PeriodPair) (c : ℂ) :
    Function.Surjective (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L c (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, sumDef_200, h0⟩
  · exact ⟨0, abelian_heights_eq_zero_lem_192 L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := abelian_heights_eq_lem_2830 L (x0 + c / 3)
    have hx : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L c z = x0 := by simp [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, hPz]
    have e1 := (abelian_heights_prop_lem_518 L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652] at e1 e0
    have hy : (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L z - sumDef_200) * (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L z + sumDef_200) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [abelian_heights_eq_lem_126 L c hz]
      exact abelian_heights_eq_lem_1560 hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [abelian_heights_eq_lem_866 L c hz, abelian_heights_eq_lem_126 L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine abelian_heights_eq_lem_1560 hx ?_
      simp only [WeierstrassCurve.Affine.negY, AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652]
      linear_combination -h

theorem abelian_heights_mem_of_deriv_lem_2 (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L 0 (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L 0) a =
      AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_532 L 0 (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L 0) b := by
    rw [abelian_heights_eq_lem_126 L 0 ha, abelian_heights_eq_lem_126 L 0 hb]
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122, hP, hD]
  have h1 := abelian_heights_eq_lem_1754 L 0 a (-b)
  rw [abelian_heights_eq_lem_866 L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (abelian_heights_iff_lem_162 L 0 (a - b)).mp h1

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem abelian_heights_eq_lem_1678 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsDerivMemPred6 := fun L a b ha hb hP hD =>
  AbelianHeightsNs260.abelian_heights_mem_of_deriv_lem_2 L a b ha hb hP hD

theorem abelian_heights_eq_lem_1908 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsEqPred166 := fun L c w z hw => AbelianHeightsNs260.abelian_heights_eq_lem_3196 L c w z hw

theorem abelian_heights_eq_lem_2818 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsEqPred1186 := fun L c a b => AbelianHeightsNs260.abelian_heights_eq_lem_1754 L c a b

theorem abelian_heights_eq_lem_1746 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsExistsPred8 := fun L x0 => AbelianHeightsNs260.abelian_heights_eq_lem_2830 L x0

theorem matrix_linear_eq_lem_13076 : AbelianHeightsNs446.MatrixLinearNs1640.U.PolynomialRingsNs2000 := fun L c =>
  ⟨AbelianHeightsNs260.abelian_heights_eq_lem_1754 L c, AbelianHeightsNs260.abelian_heights_iff_lem_162 L c, AbelianHeightsNs260.surj_prop_lem_56 L c⟩

end AbelianHeightsNs446.MatrixLinearNs1640
