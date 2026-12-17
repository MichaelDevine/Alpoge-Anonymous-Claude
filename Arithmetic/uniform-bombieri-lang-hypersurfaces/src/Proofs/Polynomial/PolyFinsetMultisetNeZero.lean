import Mathlib
import Proofs.Polynomial.Poly
import Proofs.Polynomial.PolyFinrankSubmoduleEq
import Proofs.Polynomial.PolyFinrankSubmodule4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

variable {L : Type} [Field L]

theorem aux_sym_2359 [CharZero L] {m : ℕ} {aux_sym_1797 : L[X][X]} (h_step_10452 : AuxNs699 m aux_sym_1797) :
    ((auxDef_3113 aux_sym_1797 ∩ auxDef_3113 (derivative aux_sym_1797)).Finite ∧
        (auxDef_3113 aux_sym_1797 ∩ auxDef_3113 (derivative aux_sym_1797)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, aux_sym_1797.leadingCoeff.eval x ≠ 0 → (aux_sym_1797.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ auxDef_3113 aux_sym_1797 → (x, y) ∉ auxDef_3113 (derivative aux_sym_1797)) →
        {y : L | (x, y) ∈ auxDef_3113 aux_sym_1797}.ncard = polyDef_208 aux_sym_1797 := by
  classical
  refine ⟨?_, ?_⟩
  · have aux_sym_903 : derivative aux_sym_1797 ∈ box m m := by
      show aux_decl_550 (derivative aux_sym_1797) ≤ m ∧ polyDef_208 (derivative aux_sym_1797) ≤ m
      refine ⟨C.poly_coeff_iff_lem_6.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.poly_coeff_iff_lem_6.mp le_rfl (j + 1)).trans h_step_10452.2.2.1
      · exact (natDegree_derivative_le aux_sym_1797).trans ((Nat.sub_le _ _).trans h_step_10452.2.2.2.2)
    have hdvd : ¬ aux_sym_1797 ∣ derivative aux_sym_1797 := by
      intro h
      have hb : 1 ≤ polyDef_208 aux_sym_1797 := h_step_10452.2.2.2.1
      have aux_sym_8921 : aux_sym_1797.natDegree ≠ 0 := by
        intro h0
        have : polyDef_208 aux_sym_1797 = 0 := h0
        omega
      have aux_sym_6653 : derivative aux_sym_1797 ≠ 0 := fun h0 => aux_sym_8921 (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h aux_sym_6653
      have e2 := natDegree_derivative_lt aux_sym_8921
      omega
    have hfin : (auxDef_3113 aux_sym_1797 ∩ auxDef_3113 (derivative aux_sym_1797)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := aux_sym_2246 h_step_10452 aux_sym_903 hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := aux_sym_2246 h_step_10452 aux_sym_903 hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc aux_sym_2720 hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = aux_sym_1797.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at aux_sym_2720
    have aux_sym_8921 : f.natDegree = polyDef_208 aux_sym_1797 := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at aux_sym_8921
      have := h_step_10452.2.2.2.1
      omega
    have aux_sym_398 : ∀ y, f.eval y = evalEval x y aux_sym_1797 := fun y => by rw [hf, map_evalRingHom_eval]
    have h_step_14986 : ∀ y, (derivative f).eval y = evalEval x y (derivative aux_sym_1797) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have h_step_35044 : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, aux_sym_398] at hr
      rw [IsRoot.def, h_step_14986] at hdr
      exact hno y hr hdr
    have h_step_10179 : {y : L | (x, y) ∈ auxDef_3113 aux_sym_1797} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, aux_sym_398]
      exact Iff.rfl
    rw [h_step_10179, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup h_step_35044,
      ← aux_sym_2720.natDegree_eq_card_roots, aux_sym_8921]

end AuxNs604
