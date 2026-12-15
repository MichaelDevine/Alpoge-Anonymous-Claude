import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.MatrixLinear.MatrixLinearNs184CoeffEq530
import Proofs.CombinatoricsGraph.MatrixLinearNs184CombinatoricsGraph336

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

variable {L : Type} [Field L]

theorem ArtinGaloisNs714 [CharZero L] {m : ℕ} {towerBound : L[X][X]} (h_submodule_mem_hyp_12 : MatrixLinearNs232 m towerBound) :
    ((polyAbsDef towerBound ∩ polyAbsDef (derivative towerBound)).Finite ∧
        (polyAbsDef towerBound ∩ polyAbsDef (derivative towerBound)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, towerBound.leadingCoeff.eval x ≠ 0 → (towerBound.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ polyAbsDef towerBound → (x, y) ∉ polyAbsDef (derivative towerBound)) →
        {y : L | (x, y) ∈ polyAbsDef towerBound}.ncard = natDegDef_22 towerBound := by
  classical
  refine ⟨?_, ?_⟩
  · have prod_prop_lem : derivative towerBound ∈ box m m := by
      show polyNatDegDef (derivative towerBound) ≤ m ∧ natDegDef_22 (derivative towerBound) ≤ m
      refine ⟨C.coeff_nat_deg_iff_lem_6.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.coeff_nat_deg_iff_lem_6.mp le_rfl (j + 1)).trans h_submodule_mem_hyp_12.2.2.1
      · exact (natDegree_derivative_le towerBound).trans ((Nat.sub_le _ _).trans h_submodule_mem_hyp_12.2.2.2.2)
    have hdvd : ¬ towerBound ∣ derivative towerBound := by
      intro h
      have hb : 1 ≤ natDegDef_22 towerBound := h_submodule_mem_hyp_12.2.2.2.1
      have IsPolyCoeffNatDegLePred6 : towerBound.natDegree ≠ 0 := by
        intro h0
        have : natDegDef_22 towerBound = 0 := h0
        omega
      have core_arithmetic_exists_lem_828 : derivative towerBound ≠ 0 := fun h0 => IsPolyCoeffNatDegLePred6 (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h core_arithmetic_exists_lem_828
      have e2 := natDegree_derivative_lt IsPolyCoeffNatDegLePred6
      omega
    have hfin : (polyAbsDef towerBound ∩ polyAbsDef (derivative towerBound)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := ArtinGaloisNs674 h_submodule_mem_hyp_12 prod_prop_lem hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := ArtinGaloisNs674 h_submodule_mem_hyp_12 prod_prop_lem hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc mvpoly_poly_submodule_exists_lem_6 hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = towerBound.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at mvpoly_poly_submodule_exists_lem_6
    have IsPolyCoeffNatDegLePred6 : f.natDegree = natDegDef_22 towerBound := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at IsPolyCoeffNatDegLePred6
      have := h_submodule_mem_hyp_12.2.2.2.1
      omega
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ y, f.eval y = evalEval x y towerBound := fun y => by rw [hf, map_evalRingHom_eval]
    have h_step_hyp_17000 : ∀ y, (derivative f).eval y = evalEval x y (derivative towerBound) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have h_step_hyp_39696 : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, matrix_linear_eq_of_mvpoly_poly_lem_12] at hr
      rw [IsRoot.def, h_step_hyp_17000] at hdr
      exact hno y hr hdr
    have h_closed_hyp_32 : {y : L | (x, y) ∈ polyAbsDef towerBound} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact Iff.rfl
    rw [h_closed_hyp_32, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup h_step_hyp_39696,
      ← mvpoly_poly_submodule_exists_lem_6.natDegree_eq_card_roots, IsPolyCoeffNatDegLePred6]

end MatrixLinearNs184
