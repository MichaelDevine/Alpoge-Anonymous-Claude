import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_decl_626 : auxDef_8260 := by
  intro cl hK k F _ _ _ _ X E T M u t hu aux_sym_8921
  have hM := cl.aux_sym_7194
  have hA := cl.aux_sym_3120
  have hP1 : ∀ P : aux_sym_9762 k F, P.aux_sym_61 P.aux_sym_350 = 1 := fun P => P.aux_eq_lem_12895 cl.fld_1474
  have hP0 : ∀ P : aux_sym_9762 k F, P.aux_sym_350 ≠ 0 := fun P => P.aux_ne_zero_lem_266 cl.fld_1474
  set aux_sym_6412 : AuxNs84 k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with h_step_33150
  have h_step_22245 : ∀ Q, aux_sym_6412 Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [h_step_33150, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have h_step_45259 : aux_sym_6412.aux_sym_377 = ∑ Q ∈ T, (M Q : ℤ) := by
    show auxDef_6724 (k := k) (F := F) aux_sym_6412 = _
    rw [h_step_33150, map_sum]
    exact Finset.sum_congr rfl fun Q _ => finsupp_eq_lem_38 Q _
  have h_step_42058 : 2 * (aux_sym_2928 k F : ℤ) - 2 < (E - aux_sym_6412).aux_sym_377 := by
    rw [aux_lem_22815, h_step_45259]
    exact_mod_cast aux_sym_8921
  have aux_sym_6199 := ((hK k F X).2 (E - aux_sym_6412)).2.2.2.2.2.2 h_step_42058
  let c : aux_sym_9762 k F → ℤ → k := fun P i => t P i.toNat
  let poly : aux_sym_9762 k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aux_sym_350 ^ i
  choose aux_sym_6520 h_step_51210 h_step_41551 using fun P => aux_sym_6199 P (poly P / u P)
  have aux_sym_8159 : ∀ P : aux_sym_9762 k F, P.aux_decl_218 1 (poly P) := by
    intro P
    show P.aux_decl_218 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aux_sym_350 ^ i)
    refine P.sum_mem_of_finset_lem_38 hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.aux_decl_218 i (P.aux_sym_350 ^ i) := Or.inr (by rw [P.aux_eq_lem_11419 hM (hP0 P), hP1 P, mul_one])
    have h2 := P.aux_sym_1014 hM (P.aux_sym_1816 cl.fld_124 (c P i)) hz
    rw [zero_add] at h2
    exact P.aux_lem_27824 hi1 h2
  have h_step_1990 : ∀ P ∈ T, aux_sym_6520 P ∈ aux_sym_2217 k E := by
    intro P hP
    rw [cl.aux_sym_3971]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.aux_decl_218 (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.aux_decl_218 (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.aux_eq_lem_15486 hM (hu Q hP).1, (hu Q hP).2])
        have := Q.aux_sym_1014 hM (aux_sym_8159 Q) hinv
        exact Q.aux_lem_27824 (by omega) this
      have h1 : Q.aux_decl_218 (-E Q) (aux_sym_6520 Q - poly Q / u Q) :=
        Q.aux_lem_27824 (by rw [Finsupp.sub_apply, h_step_22245]; split_ifs <;> omega) (h_step_51210 Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.aux_lem_27824 (by rw [Finsupp.sub_apply, h_step_22245]; split_ifs <;> omega) (h_step_41551 P Q hQ)
  refine ⟨∑ P ∈ T, aux_sym_6520 P, Submodule.sum_mem _ h_step_1990, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have h_step_24403 : (E - aux_sym_6412) P = E P - M P := by rw [Finsupp.sub_apply, h_step_22245, if_pos hP]
  have hu' : P.aux_decl_218 (E P + 1) (u P) := Or.inr huo.ge
  have h_step_12352 : P.aux_decl_218 (M P + 1) ((∑ Q ∈ T, aux_sym_6520 Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, aux_sym_6520 Q) * u P - poly P =
        (aux_sym_6520 P - poly P / u P) * u P + (∑ Q ∈ T.erase P, aux_sym_6520 Q) * u P := by
      rw [← Finset.add_sum_erase T aux_sym_6520 hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.aux_sym_1014 hM (h_step_51210 P) hu'
      rw [h_step_24403] at this
      exact P.aux_lem_27824 (by omega) this
    · have hs : P.aux_decl_218 (-(E - aux_sym_6412) P) (∑ Q ∈ T.erase P, aux_sym_6520 Q) :=
        P.sum_mem_of_finset_lem_38 hA _ _ _ fun Q hQ => h_step_41551 Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.aux_sym_1014 hM hs hu'
      rw [h_step_24403] at this
      exact P.aux_lem_27824 (by omega) this
  have hg : P.aux_decl_218 0 (((∑ Q ∈ T, aux_sym_6520 Q) * u P - poly P) * P.aux_sym_350 ^ (-((M P : ℤ) + 1))) := by
    have hz : P.aux_decl_218 (-((M P : ℤ) + 1)) (P.aux_sym_350 ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.aux_eq_lem_11419 hM (hP0 P), hP1 P, mul_one])
    have := P.aux_sym_1014 hM h_step_12352 hz
    simpa using this
  have heq : (∑ Q ∈ T, aux_sym_6520 Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.aux_sym_350 ^ i) +
      P.aux_sym_350 ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, aux_sym_6520 Q) * u P - poly P) * P.aux_sym_350 ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.fld_1145 k F P P.aux_sym_350 _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end aux_sym_5167.AuxNs6291.AuxNs417
