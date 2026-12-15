import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J.AbelianHeightsNs220

open Filter Topology

noncomputable section

theorem abelian_heights_eq_of_deriv_lem_14 {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (has_deriv_eq_lem_62 : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have matrix_linear_le_lem_2040 : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have polynomial_rings_le_lem_1078 : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr has_deriv_eq_lem_62] at this
  have core_arithmetic_le_lem_1400 : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp coeff_ne_zero_of_val_lem
  rw [← hn] at matrix_linear_le_lem_2040 core_arithmetic_le_lem_1400
  rw [core_arithmetic_le_lem_1400] at polynomial_rings_le_lem_1078
  rw [← polynomial_rings_le_lem_1078] at matrix_linear_le_lem_2040
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have matrix_linear_eq_zero_lem_1192 : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ matrix_linear_le_lem_2040

theorem has_deriv_eq_lem_30 {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem abelian_heights_eventually_lem_14 (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem abelian_heights_eq_of_deriv_lem_12 (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (abelian_heights_eventually_lem_14 L ha).and (abelian_heights_eventually_lem_14 L' ha')
  have h_step_hyp_21712 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have core_arithmetic_eq_lem_13466 : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine abelian_heights_eq_of_deriv_lem_14 (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (h_step_hyp_21712.sub core_arithmetic_eq_lem_13466) (analyticAt_const.mul (h_step_hyp_21712.add core_arithmetic_eq_lem_13466)) ?_ ?_ ?_ ?_
  · exact matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun z hz => ((has_deriv_eq_lem_30 (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.has_deriv_deriv_prop_lem_6 L hz.1)).sub
      (has_deriv_eq_lem_30 (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.has_deriv_deriv_prop_lem_6 L' hz.2))).deriv
  · refine matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun z hz => ?_
    refine ((has_deriv_eq_lem_30 (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.has_deriv_deriv_prop_lem_14 L hz.1)).sub
      (has_deriv_eq_lem_30 (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.has_deriv_deriv_prop_lem_14 L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem abelian_heights_eq_of_deriv_lem_2 (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with h_step_hyp_53412
  have h_step_hyp_61662 : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [h_step_hyp_53412, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_2510 L).image _).union
      ((AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_2510 L').image _)).mono hsub
  have hO : IsPreconnected O := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_1994 h_step_hyp_61662
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (abelian_heights_eq_of_deriv_lem_12 L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem abelian_heights_mem_lem_42 (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_ne_lem_16 L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (abelian_heights_eventually_lem_14 L' hc)
  filter_upwards [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eventually_lem L, e2] with w hw1 core_arithmetic_exists_lem_718
  have matrix_linear_eq_lem_13028 : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_iff_lem_156 L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact core_arithmetic_exists_lem_718
  have := hF _ matrix_linear_eq_lem_13028 hz2
  rw [show w + l - a + a = w + l by ring, AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_2896 L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem abelian_heights_le_lem_410 (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := abelian_heights_mem_lem_42 L L' a a' hF hl
  have h2 := abelian_heights_mem_lem_42 L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem abelian_heights_eq_lem_890 : PolynomialRingsNs360.P.IsCombinatoricsGraphEqPred22 := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_exists_lem_58 (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_2510 L)
  have hE : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L' 0 = AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L 0 := by
    simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, h2, h3]
  have hns : (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652 L' 0).toAffine.Nonsingular (AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 L 0 a)
      (AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 L a) := by
    rw [hE]
    exact AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_prop_lem_518 L 0 ha
  obtain ⟨a', ha'⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.surj_prop_lem_56 L' 0 (.some _ _ hns)
  have h_step_hyp_28118 : a' ∉ L'.lattice := by
    intro hm
    rw [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_zero_lem_192 L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_eq_lem_126 L' 0 h_step_hyp_28118] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := abelian_heights_eq_of_deriv_lem_2 L L' h2 ha h_step_hyp_28118 hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (abelian_heights_le_lem_410 L L' a a' hF) (abelian_heights_le_lem_410 L' L a' a hF')

end

end PolynomialRingsNs360.J.AbelianHeightsNs220

namespace PolynomialRingsNs360.J

theorem abelian_heights_eq_lem_216 : PolynomialRingsNs360.P.IsCombinatoricsGraphEqPred22 := AbelianHeightsNs220.abelian_heights_eq_lem_890

end PolynomialRingsNs360.J
