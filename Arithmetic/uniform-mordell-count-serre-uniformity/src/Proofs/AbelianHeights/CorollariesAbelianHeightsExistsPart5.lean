module
public import Proofs.AbelianHeights.CorollariesPolyDeriv4
public import Proofs.PolynomialRings.CorollariesEmbeddingPolynomialRingsEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticIffPart3
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs378
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1750
public import Proofs.AbelianHeights.CorollariesInj142

@[expose] public section

namespace Corollaries

open WeierstrassCurve

open Classical in
private theorem abelian_heights_exists_of_prime_lem {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hT : addOrderOf T = p) (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    ∃ (e s : F) (h : W.toAffine.Nonsingular e s), k • T = .some e s h ∧ s ≠ 0 := by
  obtain ⟨schemes_curves_mem_lem_272, hkp⟩ := Finset.mem_Ico.mp hk
  have coeff_ne_zero_of_val_lem : ∀ m : ℕ, 0 < m → m < 2 * p → m ≠ p → m • T ≠ 0 := by
    intro m hm0 hm hmp h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have core_arithmetic_exists_lem_758 : k • T ≠ 0 := coeff_ne_zero_of_val_lem k (by omega) (by omega) (by omega)
  match hQ : k • T with
  | .zero => exact absurd hQ core_arithmetic_exists_lem_758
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
    refine coeff_ne_zero_of_val_lem (2 * k) (by omega) (by omega) (fun h2p => ?_) h2
    have h_step_hyp_43548 := hp.eq_one_or_self_of_dvd 2 ⟨k, h2p.symm⟩
    omega

open Classical in
theorem abelian_heights_eq_lem_1380 : PrimeStruct34 := by
  intro F _ _ W p T h₁ h₂ h₃ hΔ hp h5 hT
  rw [core_arithmetic_iff_lem_364]
  refine core_arithmetic_eq_zero_of_deg_lem_2 _ _ _ _ (fun k hk => ?_) (deg_lt_lem_10 _ _ _ _)
  obtain ⟨e, s, h, hQ, hs⟩ := abelian_heights_exists_of_prime_lem W p T h₁ h₃ hp h5 hT k hk
  have hx : (k • T).xRep 0 = e := by simp [hQ, Affine.Point.xRep_some]
  have h_mem_hyp_2010 : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  rw [hx]
  exact polynomial_rings_eq_lem_4412 F W.a₄ W.a₆ e s _ _ h_mem_hyp_2010 hs (RatFunc.isCoprime_num_denom _)
    (deg_lt_lem_10 _ _ _ _)
    (abelian_heights_prop_lem_106 W p T h₁ h₂ h₃ hT k hk e s h hQ)

end Corollaries
