module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma convex_measure_eq_lem_2020 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    twoCubic W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * twoCubic (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [twoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem abelian_heights_eq_lem_1898 : IsAbelianHeightsEqPred406 := by
  classical
  intro h_mem_hyp_2430 K _ W C
  obtain ⟨e, he⟩ := h_mem_hyp_2430 K W C
  refine ⟨e, fun p T _ hT => ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h_mem_hyp_2636 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ h_mem_hyp_2636, convex_measure_eq_lem_2020]
  rw [abelianHeightsDef_502, abelianHeightsDef_502, mvpoly_poly_tot_deg_le_lem_206, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

end Corollaries
