module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 WeierstrassCurve

private lemma eq_of_weierstrass_lem_14 {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    aux_sym_5228 W = aux_sym_9553 W.Δ.natAbs := by
  unfold aux_sym_5228 prodDef_40 aux_sym_9553
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_step_3224 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_step_3224 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma aux_le_lem_1095 {n : ℕ} (hn : n ≠ 0) : aux_sym_9553 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem aux_lem_20756 : auxDef_7961 := by
  intro M hM W p hΔ hcop hN hp h_step_39048
  by_contra h_step_34892
  obtain ⟨-, h_step_43959⟩ := hM W p hΔ hcop hp h_step_39048 h_step_34892
  rw [eq_of_weierstrass_lem_14 hcop] at hN
  have := aux_le_lem_1095 (Int.natAbs_ne_zero.mpr hΔ)
  omega

end AuxNs3019.AuxNs4284
