import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_25923 : auxDef_8868 := by
  intro cl hK aux_sym_9857 hL k F _ _ _ _ X i s hs
  have hM := cl.aux_sym_7194
  have hloc := (hK k F X).1
  have first : ∀ (P : aux_sym_9762 k F) (e e' : ℤ), s ∈ box (aux_decl_367 P e) (aux_decl_367 P e') →
      P.aux_decl_218 (e + e' - i * X.K P) (aux_sym_7426 X.D i s) := by
    intro P e e' aux_sym_903
    obtain ⟨z, hz⟩ := cl.fld_1474 k F P
    have h_step_18726 : z ≠ 0 := fun h => by
      rw [h, aux_sym_9762.aux_sym_210] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P hz
    obtain ⟨aux_sym_6589, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have aux_sym_5406 : ∀ n : ℤ, P.aux_decl_218 (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.aux_eq_lem_11419 hM h_step_18726, hz]; simp)
    have h_step_12530 : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (aux_decl_367 P 0) (aux_decl_367 P 0) := by
      refine aux_mem_lem_1640 (fun f hf => ?_) (fun f hf => ?_) aux_sym_903
      · rw [hloc] at hf ⊢
        simpa using P.aux_sym_1014 hM (aux_sym_5406 e) hf
      · rw [hloc] at hf ⊢
        simpa using P.aux_sym_1014 hM (aux_sym_5406 e') hf
    have hreg : P.aux_decl_218 0 (aux_sym_7426 ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine of_submodule_lem_39 (p := fun t => P.aux_decl_218 0 (aux_sym_7426 ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) h_step_12530
      · rw [eq_of_derivation_lem_311]
        rw [hloc] at hf hg
        simpa using P.aux_sym_1014 hM hf (((aux_sym_9857 k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.aux_sym_3120 k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : aux_sym_7426 X.D i s = 0
    · rw [hg0]
      exact P.aux_sym_10205 _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ h_step_18726) (zpow_ne_zero _ h_step_18726)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have aux_sym_8200 := (P.aux_iff_lem_967 (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ h_step_18726) (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hM h_step_18726, P.aux_eq_lem_11419 hM h_step_18726,
        P.aux_lem_108 hM hw0, P.aux_eq_lem_15486 hM hDz, hz] at aux_sym_8200
      rw [hKP]
      linarith
  refine ⟨first, fun E E' aux_sym_903 => ?_⟩
  rw [cl.aux_sym_3971]
  intro P
  have hLE := ((hK k F X).2 E).1
  have h_step_40635 := ((hK k F X).2 E').1
  have hb : s ∈ box (aux_decl_367 P (-E P)) (aux_decl_367 P (-E' P)) :=
    aux_lem_19508 (by rw [hLE]; exact iInf_le _ P) (by rw [h_step_40635]; exact iInf_le _ P) aux_sym_903
  refine P.aux_lem_27824 (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end aux_sym_5167.AuxNs6291.AuxNs417
