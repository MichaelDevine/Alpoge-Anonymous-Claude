import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs

open Filter Topology

noncomputable section


theorem complex_lem_297 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem of_complex_lem_194 {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem eventually_nhds_ne_zero_of_complex_lem_2 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_step_34296 : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) h_step_34296
  · exact h

theorem eq_zero_of_complex_lem_3 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (h_step_34296 : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := eventually_nhds_ne_zero_of_complex_lem_2 hc hF hp h_step_34296 hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_step_1294
  by_contra aux_sym_8036
  exact hz aux_sym_8036 h_step_1294.2

theorem eq_of_complex_deriv_lem_13 (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem weierstrass_eq_of_complex_lem_13 (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem weierstrass_eq_of_complex_lem_30 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem eq_of_complex_lem_315 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem weierstrass_complex_eq_lem_6 (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with h_step_45057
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
      by_cases h_step_43379 : u = z
      · subst h_step_43379; simp [h_step_45057, hz]
      · have h_step_35218 : u ∉ L.lattice := fun h => hu ⟨h, h_step_43379⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr h_step_43379
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [weierstrass_eq_of_complex_lem_13 L hz u]
          field_simp
          ring
        simp only [h_step_45057, h_step_35218, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [h_step_45057, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [h_step_45057, hmem, weierstrass_eq_of_complex_lem_30 L z hl]
  have h1 := eq_of_complex_deriv_lem_13 L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [h_step_45057, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem weierstrass_nhds_ne_of_complex_lem_2 (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem complex_eventually_ne_lem (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem weierstrass_ne_of_complex_lem (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply weierstrass_nhds_ne_of_complex_lem_2 L (analyticAt_const (v := a))
  filter_upwards [complex_eventually_ne_lem L] with z hz
  exact h z hz

theorem aux_ne_zero_lem_993 (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := of_complex_lem_194 (complex_lem_297 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, aux_sym_8036⟩ := weierstrass_ne_of_complex_lem L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact aux_sym_8036 (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem weierstrass_deriv_of_complex_lem_6 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem weierstrass_nhds_of_complex_lem_3 (L : PeriodPair) {v : ℂ} (aux_sym_6589 : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds aux_sym_6589] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem weierstrass_deriv_of_complex_lem_11 (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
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
    intro v aux_sym_6589 aux_sym_8036
    have hD := (L.analyticOnNhd_derivWeierstrassP v aux_sym_6589).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := weierstrass_deriv_of_complex_lem_6 L aux_sym_6589
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (weierstrass_nhds_of_complex_lem_3 L aux_sym_6589))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero aux_sym_8036)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := aux_ne_zero_lem_993 L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := of_complex_lem_194 (complex_lem_297 L)
  have hiso := eventually_nhds_ne_zero_of_complex_lem_2 hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have aux_sym_398 : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v aux_sym_6589 h_step_43541
    rw [key v h_step_43541 aux_sym_6589, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (aux_sym_398.mono fun v aux_sym_6589 => aux_sym_6589.symm))
  exact sub_eq_zero.mp this

theorem ne_of_complex_continuous_lem {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem of_complex_lem_560 {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using of_complex_lem_194 h

theorem nonempty_of_complex_lem_2 {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem iff_of_complex_lem_108 (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem aux_ne_zero_lem_918 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem eq_zero_of_complex_lem_61 (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem weierstrass_ne_of_complex_lem_3 (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have h_step_51180 := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at h_step_51180
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination h_step_51180 + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := of_complex_lem_194 (complex_lem_297 L)
  have hVopen : IsOpen V := by
    have h_step_33471 := ne_of_complex_continuous_lem hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := ne_of_complex_continuous_lem h_step_33471 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, h_step_35488⟩ := aux_ne_zero_lem_993 L
    obtain ⟨p2, hp2, h_step_41975⟩ := weierstrass_ne_of_complex_lem L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := eq_zero_of_complex_lem_3 hc L.analyticOnNhd_derivWeierstrassP hp1 h_step_35488
    have c2 := eq_zero_of_complex_lem_3 hc hA2 hp2 (sub_ne_zero.mpr h_step_41975)
    refine ((complex_lem_297 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases h_step_45742 : z ∈ L.lattice
    · exact Or.inl h_step_45742
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨h_step_45742, hD0⟩
      · right
        refine ⟨h_step_45742, ?_⟩
        by_contra hPa
        exact hz ⟨h_step_45742, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have h_step_49630 : IsPreconnected V := of_complex_lem_560 hVc
  obtain ⟨p, hp⟩ := nonempty_of_complex_lem_2 hVc
  have h_step_46865 : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((iff_of_complex_lem_108 L hl).mp e), ?_, ?_⟩
    · rw [eq_of_complex_lem_315 L z hl]; exact hz.2.1
    · rw [weierstrass_eq_of_complex_lem_30 L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have h_step_54264 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [weierstrass_eq_of_complex_lem_30 L z hl, eq_of_complex_lem_315 L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have aux_sym_8036 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have aux_sym_2511 : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have aux_sym_8036 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero aux_sym_8036
    have h1 := (weierstrass_deriv_of_complex_lem_11 L hz.1).div (((weierstrass_deriv_of_complex_lem_6 L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have aux_sym_8036 : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have h_step_46627 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero aux_sym_8036)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((aux_sym_2511 z hz).inv h_step_46627).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have h_step_21224 : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have aux_sym_6647 : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := h_step_46865 p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero h_step_49630 h_step_21224 aux_sym_6647 hp1 hp
    simp only [h_step_54264 p L.ω₁ L.ω₁_mem_lattice] at e
    exact aux_ne_zero_lem_918 L (by linear_combination e)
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
    have h_step_43157 : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (aux_sym_2511 z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have aux_sym_8036 : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((h_step_43157 z hz).sub_const s).div ((h_step_43157 z hz).add_const s) aux_sym_8036).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have h_step_21224 : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have aux_sym_6647 : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have aux_sym_7039 : p + l ∈ V := h_step_46865 p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero h_step_49630 h_step_21224 aux_sym_6647 aux_sym_7039 hp
      simp only [h_step_54264 p l hl] at e
      have aux_sym_2439 : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have aux_sym_7858 : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp aux_sym_7858 with aux_sym_755 | aux_sym_755
      · exact absurd aux_sym_755 (mul_ne_zero aux_sym_2439 (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp aux_sym_755
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨aux_sym_6544, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (aux_sym_6544 : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have aux_sym_6595 : -(2 * s) * ((aux_sym_6544 : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (aux_sym_6544 : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp aux_sym_6595).resolve_left h2s
    obtain ⟨_, h_step_44242⟩ := eq_zero_of_complex_lem_61 L hrel
    have aux_sym_8197 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, h_step_44242]; simp
    rcases mul_eq_zero.mp aux_sym_8197 with h_step_33036 | h_step_33036
    · exact h2s h_step_33036
    · exact aux_ne_zero_lem_918 L h_step_33036

theorem of_complex_lem_644 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c).toAffine.Nonsingular (aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c z) (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have h_step_51180 := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031]
    linear_combination (1 / 4) * h_step_51180
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := weierstrass_ne_of_complex_lem_3 L hz hd
      intro e
      apply hns
      simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031] at e
      linear_combination e

theorem eq_of_complex_lem_50 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z = .some _ _ (of_complex_lem_644 L c hz) := by
  unfold aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20
  rw [dif_pos ⟨hz, of_complex_lem_644 L c hz⟩]

theorem eq_zero_of_complex_lem_136 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z = 0 := by
  unfold aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20
  rw [dif_neg (fun h => h.1 hz)]

theorem weierstrass_eq_of_complex_lem_2 (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [weierstrass_eq_of_complex_lem_13 L (Submodule.zero_mem _) z]
  simp

theorem weierstrass_eq_of_complex_lem_23 (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem weierstrass_deriv_of_complex_lem_12 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (weierstrass_deriv_of_complex_lem_6 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem weierstrass_deriv_of_complex_lem_9 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (weierstrass_deriv_of_complex_lem_11 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def weierstrassComplexDef_7 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def aux_sym_2133 (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem complex_mem_lem_5 (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((complex_lem_297 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem complex_lem_73 (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem complex_lem_325 (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((complex_lem_297 L).union (complex_mem_lem_5 L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem weierstrass_complex_lem_3 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem complex_analytic_lem_135 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem of_complex_lem_218 (L : PeriodPair) (w : ℂ) : IsOpen (weierstrassComplexDef_7 L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (weierstrass_complex_lem_3 L hz.2).continuousAt).continuousWithinAt
  have := ne_of_complex_continuous_lem (complex_lem_73 L w) hF 0
  convert this using 1
  ext z
  simp [weierstrassComplexDef_7, sub_eq_zero, and_assoc]

theorem of_complex_lem_696 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (weierstrassComplexDef_7 L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    of_complex_lem_560 (complex_lem_325 L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (weierstrass_complex_lem_3 L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply weierstrass_nhds_ne_of_complex_lem_2 L (weierstrass_complex_lem_3 L hw0)
    have aux_sym_398 : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [complex_eventually_ne_lem L, mem_nhdsWithin_of_mem_nhds aux_sym_398] with t aux_sym_799 aux_sym_4050
    exact sub_eq_zero.mp (hcon t ⟨aux_sym_799, aux_sym_4050⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := eq_zero_of_complex_lem_3 hpc hA hp hpne
  refine ((complex_lem_325 L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem complex_nhds_lem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[weierstrassComplexDef_7 L w] (0:ℂ)).NeBot := by
  have hd : Dense (weierstrassComplexDef_7 L w) := by simpa using (of_complex_lem_696 L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem complex_nhds_le_lem_2 (L : PeriodPair) (w : ℂ) : 𝓝[weierstrassComplexDef_7 L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem weierstrass_deriv_of_complex_lem_4 (L : PeriodPair) {w z : ℂ} (hz : z ∈ weierstrassComplexDef_7 L w) :
    HasDerivAt (aux_sym_2133 L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have aux_sym_8036 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) aux_sym_8036
  have h1 := ((weierstrass_deriv_of_complex_lem_11 L hz.1).sub (weierstrass_deriv_of_complex_lem_9 L hz.2.1)).div
    (((weierstrass_deriv_of_complex_lem_6 L hz.1).sub (weierstrass_deriv_of_complex_lem_12 L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem weierstrass_of_complex_lem_2 (L : PeriodPair) {w z : ℂ} (hz : z ∈ weierstrassComplexDef_7 L w) :
    2 * aux_sym_2133 L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have aux_sym_8036 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold aux_sym_2133
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero aux_sym_8036)

theorem ne_zero_of_complex_lem_90 (z m q r p2 d2 aux_sym_5771 aux_sym_1382 : ℂ) (h_step_18726 : z ≠ 0) (aux_sym_8036 : aux_sym_5771 - p2 ≠ 0)
    (hPz : aux_sym_5771 = q + 1 / z ^ 2) (hDz : aux_sym_1382 = r - 2 / z ^ 3) (hl : 2 * m * (aux_sym_5771 - p2) = aux_sym_1382 - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * aux_sym_5771 = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 h_step_18726)]
  have aux_sym_5308 : z ^ 3 * aux_sym_1382 = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 h_step_18726)]
  have h_step_40259 : 1 + z ^ 2 * (q - p2) = z ^ 2 * (aux_sym_5771 - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [h_step_40259]; exact mul_ne_zero (pow_ne_zero 2 h_step_18726) aux_sym_8036
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * aux_sym_5308
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero h_step_18726 hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem of_complex_lem_214 (c z m q r p2 d2 aux_sym_5771 aux_sym_1382 : ℂ) (h_step_18726 : z ≠ 0) (aux_sym_8036 : aux_sym_5771 - p2 ≠ 0)
    (hPz : aux_sym_5771 = q + 1 / z ^ 2) (hDz : aux_sym_1382 = r - 2 / z ^ 3) (hl : 2 * m * (aux_sym_5771 - p2) = aux_sym_1382 - d2) :
    m ^ 2 - c - (aux_sym_5771 - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := ne_zero_of_complex_lem_90 z m q r p2 d2 aux_sym_5771 aux_sym_1382 h_step_18726 aux_sym_8036 hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem of_complex_lem_788 (c z m q r p2 d2 aux_sym_5771 aux_sym_1382 aux_sym_4191 : ℂ) (h_step_18726 : z ≠ 0) (aux_sym_8036 : aux_sym_5771 - p2 ≠ 0)
    (hPz : aux_sym_5771 = q + 1 / z ^ 2) (hDz : aux_sym_1382 = r - 2 / z ^ 3) (hl : 2 * m * (aux_sym_5771 - p2) = aux_sym_1382 - d2) :
    -(aux_sym_1382 / 2 + m * ((aux_sym_4191 - c / 3) - (aux_sym_5771 - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (aux_sym_4191 - q) -
        ((aux_sym_4191 - p2) / z + z * (aux_sym_4191 - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := ne_zero_of_complex_lem_90 z m q r p2 d2 aux_sym_5771 aux_sym_1382 h_step_18726 aux_sym_8036 hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem tendsto_nhds_of_complex_lem_15 {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem continuous_lem_53 (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have aux_sym_9943 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_step_44942 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (weierstrass_complex_lem_3 L hw0).continuousAt
  have h_step_3241 := (complex_analytic_lem_135 L hw0).continuousAt
  have h_step_31994 : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul h_step_44942).div_const 2).add aux_sym_9943).sub
    ((continuousAt_id.mul h_step_3241).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (aux_sym_9943.sub hPc))) h_step_31994

theorem weierstrass_eq_of_complex_lem_12 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ weierstrassComplexDef_7 L w, aux_sym_2133 L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => aux_sym_2133 L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_step_37235 : ∀ z ∈ weierstrassComplexDef_7 L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((weierstrass_deriv_of_complex_lem_4 L hz).fun_pow 2).sub_const c).sub
      ((weierstrass_deriv_of_complex_lem_6 L hz.1).sub_const (c / 3))).sub
        ((weierstrass_deriv_of_complex_lem_12 L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := weierstrass_of_complex_lem_2 L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (of_complex_lem_218 L w).exists_is_const_of_deriv_eq_zero
    (of_complex_lem_560 (of_complex_lem_696 L hw))
    (fun z hz => (h_step_37235 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_step_37235 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have aux_sym_9943 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (weierstrass_complex_lem_3 L hw0).continuousAt
  obtain ⟨nu, h_step_13830⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_step_28873 : ContinuousAt nu 0 := by rw [h_step_13830]; exact continuous_lem_53 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have h_step_7328 : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul h_step_28873).add ((continuousAt_id.pow 2).mul (h_step_28873.pow 2))).sub
      continuousAt_const).sub (aux_sym_9943.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have h_step_4308 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, h_step_13830]
    simp
    try ring
  have h_step_37732 : ∀ z ∈ weierstrassComplexDef_7 L w, X z = E z := by
    intro z hz
    have h_step_18726 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, h_step_13830]
    exact of_complex_lem_214 c z (aux_sym_2133 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) h_step_18726
      (sub_ne_zero.mpr hz.2.2) (weierstrass_eq_of_complex_lem_2 L z) (weierstrass_eq_of_complex_lem_23 L z) (weierstrass_of_complex_lem_2 L hz)
  have := complex_nhds_lem L hw
  have h1 : Tendsto E (𝓝[weierstrassComplexDef_7 L w] 0) (𝓝 (E 0)) := tendsto_nhds_of_complex_lem_15 h_step_7328
  have h2 : Tendsto E (𝓝[weierstrassComplexDef_7 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_step_37732 z hz, hK z hz])
  have h_step_15930 : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, h_step_4308]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans h_step_15930

theorem weierstrass_mem_of_complex_lem (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ weierstrassComplexDef_7 L w, -(PeriodPair.derivWeierstrassP L z / 2 + aux_sym_2133 L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      aux_sym_2133 L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have h_step_53363 : ∀ z ∈ weierstrassComplexDef_7 L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((weierstrass_deriv_of_complex_lem_11 L hz.1).div_const 2).add ((weierstrass_deriv_of_complex_lem_4 L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((weierstrass_deriv_of_complex_lem_6 L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := weierstrass_of_complex_lem_2 L hz
    have h_step_12402 := weierstrass_eq_of_complex_lem_12 L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have aux_sym_8036 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) aux_sym_8036)
    linear_combination (-(2 * aux_sym_2133 L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * h_step_12402
  obtain ⟨K, hK⟩ := (of_complex_lem_218 L w).exists_is_const_of_deriv_eq_zero
    (of_complex_lem_560 (of_complex_lem_696 L hw))
    (fun z hz => (h_step_53363 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h_step_53363 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have aux_sym_9943 := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have h_step_44942 := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (weierstrass_complex_lem_3 L hw0).continuousAt
  have h_step_3241 := (complex_analytic_lem_135 L hw0).continuousAt
  obtain ⟨nu, h_step_13830⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have h_step_28873 : ContinuousAt nu 0 := by rw [h_step_13830]; exact continuous_lem_53 L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have h_step_38122 : ∀ z ∈ weierstrassComplexDef_7 L w, Y z = E z := by
    intro z hz
    have h_step_18726 : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, h_step_13830]
    exact of_complex_lem_788 c z (aux_sym_2133 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) h_step_18726
      (sub_ne_zero.mpr hz.2.2) (weierstrass_eq_of_complex_lem_2 L z) (weierstrass_eq_of_complex_lem_23 L z) (weierstrass_of_complex_lem_2 L hz)
  have := complex_nhds_lem L hw
  have hg0 := weierstrass_deriv_of_complex_lem_12 L (w := w) (z := 0) hw0
  have aux_sym_8119 := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[weierstrassComplexDef_7 L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := aux_sym_8119.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (complex_nhds_le_lem_2 L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[weierstrassComplexDef_7 L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have aux_sym_2363 := tendsto_nhds_of_complex_lem_15 (s := weierstrassComplexDef_7 L w) aux_sym_9943
  have aux_sym_7674 := tendsto_nhds_of_complex_lem_15 (s := weierstrassComplexDef_7 L w) h_step_44942
  have aux_sym_8983 := tendsto_nhds_of_complex_lem_15 (s := weierstrassComplexDef_7 L w) hPc
  have aux_sym_8498 := tendsto_nhds_of_complex_lem_15 (s := weierstrassComplexDef_7 L w) h_step_3241
  have aux_sym_5630 := tendsto_nhds_of_complex_lem_15 (s := weierstrassComplexDef_7 L w) h_step_28873
  have aux_sym_8043 : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[weierstrassComplexDef_7 L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have h_step_50497 := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (aux_sym_2363.sub aux_sym_8983))
  have h_step_31994 : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((aux_sym_7674.div_const 2).add ((tid.mul aux_sym_5630).mul (aux_sym_8043.sub aux_sym_2363))).sub
    (((hS.add ((tid.mul (aux_sym_8043.sub aux_sym_2363)).mul (aux_sym_2363.sub aux_sym_8983))).add ((aux_sym_7674.sub aux_sym_8498).div_const 2)).div
      h_step_50497 h_step_31994))).neg
  have h2 : Tendsto E (𝓝[weierstrassComplexDef_7 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← h_step_38122 z hz, hK z hz])
  rw [hE] at h2
  have aux_sym_6589 := tendsto_nhds_unique h2 hlim
  have h_step_15930 : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [aux_sym_6589]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans h_step_15930

theorem exists_of_complex_lem_13 {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := nonempty_of_complex_lem_2 (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem weierstrass_eq_of_complex_lem_17 {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem of_complex_lem_177 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ weierstrassComplexDef_7 L w) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z + aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) (w - z) =
      aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) w := by
  have hX := weierstrass_eq_of_complex_lem_12 L c hw z hz
  have hY := weierstrass_mem_of_complex_lem L c hw z hz
  rw [eq_of_complex_lem_50 L c hz.1, eq_of_complex_lem_50 L c hz.2.1, eq_of_complex_lem_50 L c hw]
  have aux_sym_8036 : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c z ≠ aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c (w - z) := by
    simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846]
    intro e
    exact aux_sym_8036 (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have aux_sym_8119 : (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c).toAffine.slope (aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c z) (aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c (w - z))
      (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L z) (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L (w - z)) = aux_sym_2133 L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c z - aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold aux_sym_2133
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero aux_sym_8036)]
    simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [aux_sym_8119]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, aux_sym_8266.aux_sym_6392.U.aux_sym_2846]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29,
      aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031]
    linear_combination hY - aux_sym_2133 L w z * hX

theorem of_complex_lem_305 (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) (z + l) =
      aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [eq_zero_of_complex_lem_136 L c hz, eq_zero_of_complex_lem_136 L c (L.lattice.add_mem hz hl)]
  · have h_step_8231 : z + l ∉ L.lattice := fun h => hz ((iff_of_complex_lem_108 L hl).mp h)
    rw [eq_of_complex_lem_50 L c hz, eq_of_complex_lem_50 L c h_step_8231]
    simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031, weierstrass_eq_of_complex_lem_30 L z hl, eq_of_complex_lem_315 L z hl]

theorem of_complex_lem_230 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) (-z) =
      -aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [eq_of_complex_lem_50 L c hnz, eq_of_complex_lem_50 L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031,
    WeierstrassCurve.Affine.negY, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem of_complex_lem_948 (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z + aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) (w - z) =
      aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [eq_zero_of_complex_lem_136 L c hz, zero_add, sub_eq_add_neg, of_complex_lem_305 L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [eq_zero_of_complex_lem_136 L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, of_complex_lem_305 L c w (L.lattice.neg_mem hwz)]
  have aux_sym_10729 := of_complex_lem_696 L hwz
  have h_step_34297 : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((complex_lem_297 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have h_step_13253 : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := weierstrass_ne_of_complex_lem L (PeriodPair.weierstrassP L z)
    exact eq_zero_of_complex_lem_3 (of_complex_lem_194 (complex_lem_297 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have aux_sym_1455 : {t : ℂ | z + t ∈ (weierstrassComplexDef_7 L w)ᶜ}.Countable := by
    refine ((of_complex_lem_696 L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := exists_of_complex_lem_13
    (((aux_sym_10729.union (complex_lem_297 L)).union (h_step_34297.union h_step_13253)).union aux_sym_1455)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := of_complex_lem_177 L c hwz h1
  have g2 : z ∈ weierstrassComplexDef_7 L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have aux_sym_8244 := of_complex_lem_177 L c hw h5
  have aux_sym_10718 := of_complex_lem_177 L c h3 g2
  rw [show z + t - z = t by ring] at aux_sym_10718
  rw [show w - (z + t) = w - z - t by ring] at aux_sym_8244
  rw [← g1, ← add_assoc, aux_sym_10718, aux_sym_8244]

theorem of_complex_lem_483 (L : PeriodPair) (c a b : ℂ) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) (a + b) =
      aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) a + aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [eq_zero_of_complex_lem_136 L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [eq_zero_of_complex_lem_136 L c ha, eq_zero_of_complex_lem_136 L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, of_complex_lem_305 L c (-a) hab,     of_complex_lem_230 L c ha, add_neg_cancel]
  · have := of_complex_lem_948 L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem iff_of_complex_lem_110 (L : PeriodPair) (c z : ℂ) :
    aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, eq_zero_of_complex_lem_136 L c⟩
  by_contra hz
  rw [eq_of_complex_lem_50 L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem surjective_of_complex_lem_2 (L : PeriodPair) (c : ℂ) :
    Function.Surjective (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L c (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, aux_sym_3129, h0⟩
  · exact ⟨0, eq_zero_of_complex_lem_136 L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := weierstrass_complex_eq_lem_6 L (x0 + c / 3)
    have hx : aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L c z = x0 := by simp [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, hPz]
    have e1 := (of_complex_lem_644 L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29] at e1 e0
    have hy : (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L z - aux_sym_3129) * (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L z + aux_sym_3129) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [eq_of_complex_lem_50 L c hz]
      exact weierstrass_eq_of_complex_lem_17 hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [of_complex_lem_230 L c hz, eq_of_complex_lem_50 L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine weierstrass_eq_of_complex_lem_17 hx ?_
      simp only [WeierstrassCurve.Affine.negY, aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29]
      linear_combination -h

theorem mem_of_weierstrass_complex_lem_2 (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L 0 (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L 0) a =
      aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_20 L 0 (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L 0) b := by
    rw [eq_of_complex_lem_50 L 0 ha, eq_of_complex_lem_50 L 0 hb]
    simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031, hP, hD]
  have h1 := of_complex_lem_483 L 0 a (-b)
  rw [of_complex_lem_230 L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (iff_of_complex_lem_110 L 0 (a - b)).mp h1

end

end aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_17107 : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_22 := fun L a b ha hb hP hD =>
  WeierstrassSubmoduleNs.mem_of_weierstrass_complex_lem_2 L a b ha hb hP hD

theorem aux_lem_19582 : aux_sym_8266.aux_sym_6392.U.complexDef_103 := fun L c w z hw => WeierstrassSubmoduleNs.of_complex_lem_948 L c w z hw

theorem aux_lem_29098 : aux_sym_8266.aux_sym_6392.U.complexDef_649 := fun L c a b => WeierstrassSubmoduleNs.of_complex_lem_483 L c a b

theorem aux_lem_18034 : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_2 := fun L x0 => WeierstrassSubmoduleNs.weierstrass_complex_eq_lem_6 L x0

theorem aux_lem_31045 : aux_sym_8266.aux_sym_6392.U.aux_sym_9513 := fun L c =>
  ⟨WeierstrassSubmoduleNs.of_complex_lem_483 L c, WeierstrassSubmoduleNs.iff_of_complex_lem_110 L c, WeierstrassSubmoduleNs.surjective_of_complex_lem_2 L c⟩

end aux_sym_8266.aux_sym_6392
