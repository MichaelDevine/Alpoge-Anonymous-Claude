module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries3
public import Proofs.Polynomial.PolyPowerSeriesLaurentEq3
public import Proofs.Polynomial.PolyFinsetSum4
public import Proofs.Polynomial.PolyAlgHomFinset3
public import Proofs.Valuation.ValuationPolyRingHom2
public import Proofs.Weierstrass.WeierstrassPolyAlgHom6

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

open Classical in
private theorem ne_zero_of_weierstrass_prime_lem {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hT : addOrderOf T = p) (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    ∃ (e s : F) (h : W.toAffine.Nonsingular e s), k • T = .some e s h ∧ s ≠ 0 := by
  obtain ⟨aux_sym_6640, hkp⟩ := Finset.mem_Ico.mp hk
  have aux_sym_8036 : ∀ m : ℕ, 0 < m → m < 2 * p → m ≠ p → m • T ≠ 0 := by
    intro m hm0 hm hmp h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have aux_sym_6142 : k • T ≠ 0 := aux_sym_8036 k (by omega) (by omega) (by omega)
  match hQ : k • T with
  | .zero => exact absurd hQ aux_sym_6142
  | .some e s h =>
    refine ⟨e, s, h, rfl, fun hs => ?_⟩
    have hneg : -(k • T) = k • T := by
      rw [hQ, Affine.Point.neg_some]
      congr 1
      simp [Affine.negY, h₁, h₃, hs]
    have h2 : (2 * k) • T = 0 := by
      rw [mul_comm, mul_nsmul, two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    refine aux_sym_8036 (2 * k) (by omega) (by omega) (fun h2p => ?_) h2
    have h_step_38452 := hp.eq_one_or_self_of_dvd 2 ⟨k, h2p.symm⟩
    omega

open Classical in
theorem aux_lem_14016 : weierstrassPrimeDef_14 := by
  intro F _ _ W p T h₁ h₂ h₃ hΔ hp h5 hT
  rw [aux_iff_lem_653]
  refine eq_zero_of_finset_eval_lem _ _ _ _ (fun k hk => ?_) (aux_lt_lem_326 _ _ _ _)
  obtain ⟨e, s, h, hQ, hs⟩ := ne_zero_of_weierstrass_prime_lem W p T h₁ h₃ hp h5 hT k hk
  have hx : (k • T).xRep 0 = e := by simp [hQ, Affine.Point.xRep_some]
  have h_step_25907 : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  rw [hx]
  exact aux_lem_19909 F W.a₄ W.a₆ e s _ _ h_step_25907 hs (RatFunc.isCoprime_num_denom _)
    (aux_lt_lem_326 _ _ _ _)
    (of_weierstrass_finset_lem W p T h₁ h₂ h₃ hT k hk e s h hQ)

end AuxNs3019
