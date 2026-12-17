import Proofs.General.AuxLemmas875
import Proofs.NumberField.NumberFieldValuationLaurentEq

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open aux_sym_7962 Module AuxNs3697.AuxNs157

theorem aux_sym_382 : numberFieldLaurentFinrankDef :=
  have pull := AuxNs5246.aux_lem_18482 AuxNs3968.AuxNs204.aux_decl_89
  aux_sym_7389.aux_sym_1487 AuxNs5246.AuxNs2167
    (aux_sym_7389.aux_sym_6264 pull AuxNs5246.aux_lem_29475 aux_sym_7389.aux_sym_10521 aux_sym_7389.clear)
    (aux_sym_7389.aux_sym_6572 pull AuxNs5246.aux_lem_12260 AuxNs5246.aux_lem_4123 AuxNs5246.aux_lem_8063 aux_sym_7389.clear)

theorem aux_lem_8085 (hG : AuxNs409.AuxStruct43) (hE : laurentAlgHomDef_17) : auxDef_9334 := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.aux_sym_6148 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.aux_sym_3696 F P j hj
  have := AuxNs3697.AuxNs84.aux_lem_20417 hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, aux_sym_6589, hk⟩ := alg_hom_eq_zero_lem_2 hG hE σ hj hI
  have aux_sym_3898 : AuxNs5246.AuxNs923 g (regularOff_2 j') := by
    rw [L.ring, ← hgen]
    exact (aux_sym_7389.aux_sym_652 hG.cells AuxNs5246.AuxNs2167 F E _ 0 _ Fin.elim0 hA.2).1
  have key := aux_sym_382 E g n m _ χ _ hg hm aux_sym_3898 (finrank_of_number_field_ideal_lem AuxNs5246.AuxNs2167 L.ring hA.2.1 hk
    (h F P j I S hd hgen ((aux_lem_9180 hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.aux_sym_2377 E σ.C σ.x j' n m σ.y χ _ L.above hm aux_sym_6589]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_7012 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_step_7012, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem aux_lem_12057 : AuxNs5238 → AuxNs409.AuxStruct43 → AuxNs409.AuxNs5867 → auxDef_9334 := fun s hG _ =>
  aux_lem_8085 hG (s.fld_2232 hG.toAuxStruct184 (s.fld_280 hG.toAuxStruct184))

end aux_sym_5167.AuxNs2369.aux_sym_126
