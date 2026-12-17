import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem aux_lem_2071 : auxDef_8009 := by
  intro hC L K _ _ _ _ X E hE h_step_4225 P hP
  have hI := hC.aux_sym_3971
  have hM := hC.aux_sym_7194
  set D : AuxNs84 L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : AuxNs84.aux_sym_377 (Finsupp.single P (1 : ℤ) : AuxNs84 L K) = 1 := by
    simp [AuxNs84.aux_sym_377]
  have h_step_30953 : (2 : ℤ) * aux_sym_2928 L K ≤ D.aux_sym_377 := by
    rw [hD, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hC.fld_1093 L K X, hs1]
    rw [AuxNs84.aux_lem_25787, hC.fld_1093 L K X] at h_step_4225
    linarith
  have hnb := hC.fld_2718 L K D P h_step_30953
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : aux_sym_2217 L (D - Finsupp.single P 1) < aux_sym_2217 L D := by
    refine lt_of_le_of_ne (aux_le_lem_9854 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra aux_sym_8036
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm aux_sym_8036), sub_zero]
  rw [hQP] at hQ
  have aux_sym_2439 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_step_28252 : P.aux_sym_61 q < -((D - Finsupp.single P 1 : AuxNs84 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have aux_sym_1561 := (P.aux_iff_lem_967 aux_sym_2439).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_step_28252
  have h_step_42762 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hDz, hK⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  have hw0 : (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_18726 hDz)
  have h_step_11813 : P.aux_sym_61 (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) = 0 := by
    rw [hM L K P _ _ aux_sym_2439 hw0, P.aux_lem_108 hM (div_ne_zero h_step_18726 hDz), P.aux_eq_lem_10546 hM h_step_18726 hDz, hz]
    push_cast
    omega
  have aux_sym_6589 : P.val (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) ≠ 0 :=
    (P.aux_iff_lem_31 hC (mul_ne_zero aux_sym_2439 hw0) (Or.inr h_step_11813.ge)).2 h_step_11813
  refine ⟨(P.val (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.aux_lem_119 hC _ (Or.inr h_step_11813.ge), inv_mul_cancel₀ aux_sym_6589]

end aux_sym_5167.AuxNs6291.AuxNs3879
