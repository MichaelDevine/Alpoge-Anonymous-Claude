import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J.AuxNs2599

open Filter Topology

noncomputable section

theorem nhds_of_complex_analytic_lem_5 {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (aux_sym_5488 : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have aux_sym_9003 : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have aux_sym_6212 : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr aux_sym_5488] at this
  have aux_sym_2337 : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra aux_sym_8036
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp aux_sym_8036
  rw [← hn] at aux_sym_9003 aux_sym_2337
  rw [aux_sym_2337] at aux_sym_6212
  rw [← aux_sym_6212] at aux_sym_9003
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have aux_sym_7719 : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ aux_sym_9003

theorem deriv_of_complex_lem_13 {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem aux_lem_23388 (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem weierstrass_nhds_of_complex_lem_2 (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have aux_sym_398 := (aux_lem_23388 L ha).and (aux_lem_23388 L' ha')
  have h_step_19214 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have aux_sym_5896 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine nhds_of_complex_analytic_lem_5 (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (h_step_19214.sub aux_sym_5896) (analyticAt_const.mul (h_step_19214.add aux_sym_5896)) ?_ ?_ ?_ ?_
  · exact aux_sym_398.mono fun z hz => ((deriv_of_complex_lem_13 (aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_deriv_of_complex_lem_6 L hz.1)).sub
      (deriv_of_complex_lem_13 (aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_deriv_of_complex_lem_6 L' hz.2))).deriv
  · refine aux_sym_398.mono fun z hz => ?_
    refine ((deriv_of_complex_lem_13 (aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_deriv_of_complex_lem_11 L hz.1)).sub
      (deriv_of_complex_lem_13 (aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_deriv_of_complex_lem_11 L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem aux_lem_5666 (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with h_step_47297
  have h_step_54569 : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [h_step_47297, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.complex_lem_297 L).image _).union
      ((aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.complex_lem_297 L').image _)).mono hsub
  have hO : IsPreconnected O := aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.of_complex_lem_560 h_step_54569
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (weierstrass_nhds_of_complex_lem_2 L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem aux_sym_3319 (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_nhds_ne_of_complex_lem_2 L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (aux_lem_23388 L' hc)
  filter_upwards [aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.complex_eventually_ne_lem L, e2] with w hw1 aux_sym_5848
  have aux_sym_10234 : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.iff_of_complex_lem_108 L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact aux_sym_5848
  have := hF _ aux_sym_10234 hz2
  rw [show w + l - a + a = w + l by ring, aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.weierstrass_eq_of_complex_lem_30 L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem le_of_complex_lem_41 (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := aux_sym_3319 L L' a a' hF hl
  have h2 := aux_sym_3319 L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem aux_lem_8922 : aux_sym_1422.P.auxDef_10027 := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.exists_of_complex_lem_13 (aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.complex_lem_297 L)
  have hE : aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L' 0 = aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L 0 := by
    simp only [aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29, h2, h3]
  have hns : (aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_29 L' 0).toAffine.Nonsingular (aux_sym_8266.aux_sym_6392.U.aux_sym_2846 L 0 a)
      (aux_sym_8266.aux_sym_6392.U.aux_sym_10031 L a) := by
    rw [hE]
    exact aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.of_complex_lem_644 L 0 ha
  obtain ⟨a', ha'⟩ := aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.surjective_of_complex_lem_2 L' 0 (.some _ _ hns)
  have h_step_24855 : a' ∉ L'.lattice := by
    intro hm
    rw [aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.eq_zero_of_complex_lem_136 L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.eq_of_complex_lem_50 L' 0 h_step_24855] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, aux_sym_8266.aux_sym_6392.U.aux_sym_10031] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := aux_lem_5666 L L' h2 ha h_step_24855 hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (le_of_complex_lem_41 L L' a a' hF) (le_of_complex_lem_41 L' L a' a hF')

end

end aux_sym_1422.J.AuxNs2599

namespace aux_sym_1422.J

theorem aux_lem_2451 : aux_sym_1422.P.auxDef_10027 := AuxNs2599.aux_lem_8922

end aux_sym_1422.J
