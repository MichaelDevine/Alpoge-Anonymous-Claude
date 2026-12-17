module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open Filter Topology
open scoped PeriodPair

variable {L : PeriodPair}

private noncomputable def complexDef_260 (L : PeriodPair) (c u : ℂ) : ℂ :=
  aux_sym_5740 L u (c - u) ^ 2 / 4 - ℘[L] u - ℘[L] (c - u)

private lemma deriv_of_complex_lem_23 (hD : weierstrassDerivDef) {c u : ℂ} (hu : u ∉ L.lattice)
    (hcu : c - u ∉ L.lattice) (aux_sym_8036 : ℘[L] u ≠ ℘[L] (c - u)) :
    HasDerivAt (complexDef_260 L c) 0 u := by
  obtain ⟨hp₁, hq₁⟩ := hD L u hu
  obtain ⟨hp₂, hq₂⟩ := hD L (c - u) hcu
  have hsub : HasDerivAt (fun v ↦ c - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub c
  have hx := sub_ne_zero.2 aux_sym_8036
  have h := ((((hq₁.sub (hq₂.comp u hsub)).div (hp₁.sub (hp₂.comp u hsub)) hx).pow 2).div_const
    4).sub hp₁ |>.sub (hp₂.comp u hsub)
  convert h using 1
  · ext v
    simp [complexDef_260, aux_sym_5740]
  have r₁ := L.derivWeierstrassP_sq u hu
  have r₂ := L.derivWeierstrassP_sq (c - u) hcu
  simp only [Pi.sub_apply, Pi.div_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  linear_combination 2 * (℘'[L] u - ℘'[L] (c - u)) * (r₁ - r₂)

private lemma complex_lem_12 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  Set.to_countable _

private lemma ne_of_complex_lem_8 (hF : weierstrassComplexDef_18) (hD : weierstrassDerivDef)
    {c : ℂ} (hc : c ∉ L.lattice) :
    IsOpen {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} ∧
      IsPreconnected {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} := by
  set U := {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)}
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  constructor
  · refine isOpen_iff_mem_nhds.2 fun u ⟨hu, hcu, aux_sym_8036⟩ ↦ ?_
    have hsub : ContinuousAt (fun v ↦ c - v) u := by fun_prop
    have hcont : ContinuousAt (fun v ↦ ℘[L] v - ℘[L] (c - v)) u :=
      (hD L u hu).1.continuousAt.sub ((hD L (c - u) hcu).1.continuousAt.comp hsub)
    filter_upwards [hopen.mem_nhds hu, hsub.preimage_mem_nhds (hopen.mem_nhds hcu),
      hcont.eventually_ne (sub_ne_zero.2 aux_sym_8036)] with v aux_sym_6589 h_step_8070 hne'
    exact ⟨aux_sym_6589, h_step_8070, sub_ne_zero.1 hne'⟩
  · have h_step_40890 : (Uᶜ).Countable := by
      refine (((complex_lem_12 L).union ((complex_lem_12 L).image (c - ·))).union
        ((complex_lem_12 L).image fun l ↦ (c + l) / 2)).mono fun u hu ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not, U] at hu
      by_cases hu₁ : u ∈ L.lattice
      · exact Or.inl (Or.inl hu₁)
      by_cases hu₂ : c - u ∈ L.lattice
      · exact Or.inl (Or.inr ⟨c - u, hu₂, by ring⟩)
      rcases (hF L).2 u hu₁ (c - u) hu₂ (hu hu₁ hu₂) with h | h
      · exact Or.inr ⟨u - (c - u), h, by ring⟩
      · exact absurd (by simpa using h) hc
    simpa using (h_step_40890.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isConnected.isPreconnected

private lemma tendsto_eventually_ne_of_complex_lem (hD : weierstrassDerivDef) (hP : weierstrassTendstoNhdsDef) {c : ℂ}
    (hc : c ∉ L.lattice) :
    (∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)) ∧
      Tendsto (complexDef_260 L c) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
  obtain ⟨hA, hB⟩ := hP L
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcu : Tendsto (fun u ↦ c - u) (𝓝[≠] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hu
  have hx₂ := (hD L c hc).1.continuousAt.tendsto.comp hcu
  have hy₂ := (hD L c hc).2.continuousAt.tendsto.comp hcu
  have hden : Tendsto (fun u ↦ u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hA.sub ((hu.pow 2).mul hx₂)
  have hnum : Tendsto (fun u ↦ (u ^ 2 * ℘[L] u) ^ 2 * ℘[L] (c - u)
      + u ^ 2 * (u ^ 2 * ℘[L] u) * ℘[L] (c - u) ^ 2
      - L.g₂ / 4 * (u ^ 2 * (u ^ 2 * ℘[L] u) + u ^ 4 * ℘[L] (c - u)) - L.g₃ * u ^ 4 / 2
      - u * (u ^ 3 * ℘'[L] u) * ℘'[L] (c - u) / 2) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
    simpa using (((((hA.pow 2).mul hx₂).add (((hu.pow 2).mul hA).mul (hx₂.pow 2))).sub
      ((tendsto_const_nhds (x := L.g₂ / 4)).mul (((hu.pow 2).mul hA).add ((hu.pow 4).mul hx₂)))).sub
      (((tendsto_const_nhds (x := L.g₃)).mul (hu.pow 4)).div_const 2)).sub
      (((hu.mul hB).mul hy₂).div_const 2)
  have hU : ∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧
      u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u) ≠ 0 := by
    have h₀ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu h_step_22970
      exact fun h ↦ h_step_22970 (by simpa [h] using hu)
    filter_upwards [h₀, hcu (L.isClosed_lattice.isOpen_compl.mem_nhds hc),
      hden.eventually_ne one_ne_zero] with u h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  refine ⟨hU.mono fun u ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun h ↦ h₃ (by rw [h]; ring)⟩, ?_⟩
  refine (show Tendsto _ _ (𝓝 (℘[L] c)) by simpa using hnum.div (hden.pow 2) (by simp)).congr' ?_
  filter_upwards [hU, self_mem_nhdsWithin] with u ⟨h₁, h₂, h₃⟩ (h_step_22970 : u ≠ 0)
  have hx : ℘[L] u - ℘[L] (c - u) ≠ 0 := fun h ↦ h₃ (by rw [← mul_sub, h, mul_zero])
  have r₁ := L.derivWeierstrassP_sq u h₁
  have r₂ := L.derivWeierstrassP_sq (c - u) h₂
  simp only [complexDef_260, aux_sym_5740, Pi.div_apply]
  field_simp
  linear_combination -2 * (r₁ + r₂)

theorem aux_lem_28773 : auxDef_4503 := by
  intro hF hD hP L z w hz hw aux_sym_8036
  have hc : z + w ∉ L.lattice := fun h ↦ aux_sym_8036 <| by
    rw [show w = -z + (z + w) by ring, show -z + (z + w) = -z + (⟨z + w, h⟩ : L.lattice) from rfl,
      PeriodPair.weierstrassP_add_coe, PeriodPair.weierstrassP_neg]
  obtain ⟨hopen, hconn⟩ := ne_of_complex_lem_8 hF hD hc
  obtain ⟨aux_sym_398, hlim⟩ := tendsto_eventually_ne_of_complex_lem hD hP hc
  have h_step_25586 : z ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (z + w - u)} := by
    simpa using ⟨hz, hw, aux_sym_8036⟩
  have hderiv (v : ℂ) (aux_sym_6589 : v ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧
      ℘[L] u ≠ ℘[L] (z + w - u)}) : HasDerivAt (complexDef_260 L (z + w)) 0 v :=
    deriv_of_complex_lem_23 hD aux_sym_6589.1 aux_sym_6589.2.1 aux_sym_6589.2.2
  have hconst : Tendsto (complexDef_260 L (z + w)) (𝓝[≠] 0) (𝓝 (complexDef_260 L (z + w) z)) :=
    tendsto_const_nhds.congr' <| aux_sym_398.mono fun u hu ↦ hopen.is_const_of_deriv_eq_zero hconn
      (fun v aux_sym_6589 ↦ (hderiv v aux_sym_6589).differentiableAt.differentiableWithinAt)
      (fun v aux_sym_6589 ↦ (hderiv v aux_sym_6589).deriv) h_step_25586 hu
  simpa [complexDef_260] using tendsto_nhds_unique hlim hconst

end AuxNs3019
