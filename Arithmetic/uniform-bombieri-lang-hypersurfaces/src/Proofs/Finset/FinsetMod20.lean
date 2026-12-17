import Proofs.MvPolynomial.MvpolyPolyLinIndep4
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization5

open aux_sym_5167.AuxNs5459.AuxNs5261

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_8295 : auxDef_6659 := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B aux_sym_5944 hc hB a1 O hO
  classical
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (auxDef_7241 ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨aux_sym_3336⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (auxDef_7241 ξ t (G j)) < O.valuation (auxDef_7241 ξ t (F a0)) :=
    fun j => (aux_sym_8036 j).trans_le (ha0 a1 (Finset.mem_univ _))
  have aux_sym_10642 : O.valuation (auxDef_7241 ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt aux_sym_3336)
  have aux_sym_706 : auxDef_7241 ξ t (F a0) ≠ 0 := fun h0 => aux_sym_10642 (by rw [h0, map_zero])
  refine of_mvpoly_poly_lem_76 hD (fun B _ _ _ _ => complex_lem_167 k B) aux_sym_5944 hc hB O hO a0 aux_sym_706
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 aux_sym_10642)).2 (hlt j)

end aux_sym_5167.AuxNs5459
