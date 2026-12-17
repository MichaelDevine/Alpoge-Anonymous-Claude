module
public import Proofs.Weierstrass.WeierstrassRingHomComplex
public import Proofs.Weierstrass.WeierstrassComplexDeriv2

@[expose] public section

namespace AuxNs3019

open Filter Topology

private lemma weierstrass_deriv_eq_of_complex_lem_5 (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) {n : ℕ}
    (hn : n ≠ 0) :
    iteratedDeriv n L.weierstrassP x = (n + 1).factorial * L.sumInvPow x (n + 2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp L.isClosed_lattice.isOpen_compl x hx
  let r : NNReal := ⟨ε / 2, (half_pos hε).le⟩
  have hr0 : 0 < r := NNReal.coe_pos.mp (half_pos hε)
  have hr : Metric.closedBall x r ⊆ (L.lattice : Set ℂ)ᶜ :=
    (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hball
  have hps := (L.hasFPowerSeriesOnBall_weierstrassP x r hr0 hr).hasFPowerSeriesAt
  have h := congr($(hps.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hps).coeff n)
  simp only [FormalMultilinearSeries.coeff_ofScalars, PeriodPair.weierstrassPSeries, hn,
    ite_false] at h
  rw [div_eq_iff (by exact_mod_cast n.factorial_ne_zero)] at h
  rw [h, Nat.factorial_succ]
  push_cast
  ring

private lemma weierstrass_deriv_of_complex_lem_8 (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    deriv L.derivWeierstrassP =ᶠ[𝓝 x] fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with w hw
  exact ((aux_lem_20397 L w hw).2).deriv

private lemma weierstrass_deriv_of_complex_lem_5 (L : PeriodPair) {x : ℂ}
    (hx : x ∉ L.lattice) :
    deriv (deriv L.derivWeierstrassP) =ᶠ[𝓝 x]
      fun w ↦ 12 * L.weierstrassP w * L.derivWeierstrassP w := by
  filter_upwards [(weierstrass_deriv_of_complex_lem_8 L hx).eventually_nhds,
    L.isClosed_lattice.isOpen_compl.mem_nhds hx] with w hw h_step_10583
  have hw' : deriv L.derivWeierstrassP =ᶠ[𝓝 w] fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2 :=
    hw
  rw [hw'.deriv_eq]
  have hP := (aux_lem_20397 L w h_step_10583).1
  have := ((hP.pow 2).const_mul 6).sub_const (L.g₂ / 2)
  rw [show (fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2) =
    fun w ↦ 6 * (L.weierstrassP ^ 2) w - L.g₂ / 2 from rfl, this.deriv]
  push_cast
  ring

theorem weierstrass_eq_of_complex_lem_8 (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    L.sumInvPow x 4 = L.weierstrassP x ^ 2 - L.g₂ / 12 := by
  have h := weierstrass_deriv_eq_of_complex_lem_5 L hx (n := 2) (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one, PeriodPair.deriv_weierstrassP,
    ((aux_lem_20397 L x hx).2).deriv] at h
  norm_num [Nat.factorial] at h
  linear_combination -h / 6

theorem weierstrass_eq_of_complex_lem_32 (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    L.sumInvPow x 6 = L.weierstrassP x ^ 3 - 3 / 20 * L.g₂ * L.weierstrassP x - L.g₃ / 10 := by
  have h := weierstrass_deriv_eq_of_complex_lem_5 L hx (n := 4) (by norm_num)
  have hd : HasDerivAt (fun w ↦ 12 * L.weierstrassP w * L.derivWeierstrassP w)
      (12 * L.derivWeierstrassP x * L.derivWeierstrassP x +
        12 * L.weierstrassP x * (6 * L.weierstrassP x ^ 2 - L.g₂ / 2)) x :=
    (((aux_lem_20397 L x hx).1).const_mul 12).mul (aux_lem_20397 L x hx).2
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    PeriodPair.deriv_weierstrassP, (weierstrass_deriv_of_complex_lem_5 L hx).deriv_eq,
    hd.deriv] at h
  have hsq := L.derivWeierstrassP_sq x hx
  norm_num [Nat.factorial] at h
  linear_combination -h / 120 + hsq / 10

end AuxNs3019
