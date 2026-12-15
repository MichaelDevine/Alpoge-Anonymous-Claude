module
public import Proofs.ArtinGalois.CoreArithmeticNs1362AbelianHeightsNs574

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

namespace AbelianHeightsNs574

open Filter Topology

theorem deriv_eq_lem_298 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.sumInvPow z 4 := by
  have h := Λ.deriv_derivWeierstrassPExcept_self z
  rwa [Λ.derivWeierstrassPExcept_of_notMem z hz] at h

theorem deriv_ne_lem_2 (Λ : PeriodPair) :
    meromorphicOrderAt Λ.derivWeierstrassP 0 ≠ ⊤ := by
  intro htop
  rw [meromorphicOrderAt_eq_top_iff] at htop
  set q : ℂ → ℂ := fun w => w ^ 3 * Λ.derivWeierstrassPExcept 0 w - 2 with hq
  have hcont : ContinuousAt q 0 :=
    (continuousAt_id.pow 3).mul (Λ.analyticAt_derivWeierstrassPExcept 0).continuousAt |>.sub
      continuousAt_const
  have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (-2)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hq] using this
  have witt_subspace_eq_zero_lem_174 : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop, self_mem_nhdsWithin] with w hw hw0
    have hw0 : w ≠ 0 := hw0
    have h_step_hyp_50860 := Λ.derivWeierstrassPExcept_def 0 w
    simp only [ZeroMemClass.coe_zero, sub_zero] at h_step_hyp_50860
    rw [hq]
    simp only
    rw [h_step_hyp_50860, hw]
    field_simp
    ring
  have := tendsto_nhds_unique hlim witt_subspace_eq_zero_lem_174
  norm_num at this

theorem deriv_eventually_lem_14 (Λ : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Λ.derivWeierstrassP w ≠ 0 := by
  have h_step_hyp_1584 : MeromorphicOn Λ.derivWeierstrassP Set.univ :=
    fun x _ => Λ.meromorphic_derivWeierstrassP x
  have coeff_ne_zero_of_val_lem : meromorphicOrderAt Λ.derivWeierstrassP z ≠ ⊤ :=
    h_step_hyp_1584.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ z) (deriv_ne_lem_2 Λ)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Λ.meromorphic_derivWeierstrassP z)).1
    coeff_ne_zero_of_val_lem

theorem deriv_eq_lem_42 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice)
    (h0 : Λ.derivWeierstrassP z ≠ 0) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
    have hd := (Λ.differentiableOn_weierstrassP z hz).differentiableAt (hopen.mem_nhds hz)
    simpa using hd.hasDerivAt
  have hP' : HasDerivAt Λ.derivWeierstrassP (deriv Λ.derivWeierstrassP z) z :=
    ((Λ.differentiableOn_derivWeierstrassP z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hF := hP'.pow 2
  have hG := (((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂)).sub_const Λ.g₃
  have heq : (fun w => Λ.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      fun w => 4 * Λ.weierstrassP w ^ 3 - Λ.g₂ * Λ.weierstrassP w - Λ.g₃ := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact Λ.derivWeierstrassP_sq w hw
  have huniq := (hF.congr_of_eventuallyEq heq.symm).unique hG
  simp only [Nat.cast_ofNat] at huniq
  have key : Λ.derivWeierstrassP z * (2 * (deriv Λ.derivWeierstrassP z -
      (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2))) = 0 := by
    linear_combination huniq
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h h0
  · have h2 := (mul_eq_zero.1 h).resolve_left two_ne_zero
    exact sub_eq_zero.1 h2

theorem deriv_eq_lem_160 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  set h : ℂ → ℂ := fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)
    with hh
  have hcont : ContinuousAt h z :=
    ((Λ.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt).sub
      (((Λ.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2).const_mul 6 |>.sub
        continuousAt_const)
  have witt_subspace_eq_zero_lem_174 : Tendsto h (𝓝[≠] z) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [deriv_eventually_lem_14 Λ z,
      eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hz)] with w hw h_finrank_le_hyp_36
    rw [hh]
    simp only
    rw [deriv_eq_lem_42 Λ h_finrank_le_hyp_36 hw, sub_self]
  have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) witt_subspace_eq_zero_lem_174
  exact sub_eq_zero.1 this

end AbelianHeightsNs574

theorem abelian_heights_eq_lem_1182 : AbelianHeightsNs574 := by
  intro Λ z hz
  have h := (Λ.hasSum_sumInvPow z (r := 4) (by norm_num)).mul_left 6
  rw [← AbelianHeightsNs574.deriv_eq_lem_160 Λ hz,
    AbelianHeightsNs574.deriv_eq_lem_298 Λ hz]
  convert h using 2 with ω
  ring

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
