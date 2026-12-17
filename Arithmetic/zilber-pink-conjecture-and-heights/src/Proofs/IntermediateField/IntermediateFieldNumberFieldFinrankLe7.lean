import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs42

open IntermediateField

noncomputable section

theorem le_of_complex_lem_94 (u v : ℂ) (hu : IsAlgebraic ℚ u) (aux_sym_6589 : IsAlgebraic ℚ v) :
    aux_sym_8266.aux_decl_372 (u * v) ≤ aux_sym_8266.aux_decl_372 u + aux_sym_8266.aux_decl_372 v := by
  have hu' : IsIntegral ℚ u := isAlgebraic_iff_isIntegral.mp hu
  have hv' : IsIntegral ℚ v := isAlgebraic_iff_isIntegral.mp aux_sym_6589
  have h_step_420 : ∀ x ∈ ({u, v} : Set ℂ), IsIntegral ℚ x := by
    intro x hx
    rcases hx with rfl | hx
    · exact hu'
    · rw [Set.mem_singleton_iff.mp hx]; exact hv'
  haveI : Finite ({u, v} : Set ℂ) := ((Set.finite_singleton v).insert u).to_subtype
  haveI : FiniteDimensional ℚ (adjoin ℚ ({u, v} : Set ℂ)) := finiteDimensional_adjoin h_step_420
  haveI : NumberField (adjoin ℚ ({u, v} : Set ℂ)) := {}
  let u' : adjoin ℚ ({u, v} : Set ℂ) := ⟨u, subset_adjoin ℚ _ (Set.mem_insert u _)⟩
  let v' : adjoin ℚ ({u, v} : Set ℂ) :=
    ⟨v, subset_adjoin ℚ _ (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩
  have h1 : aux_sym_8266.aux_decl_372 u = Height.logHeight₁ u' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    aux_sym_8266.G.AuxNs3487.finrank_eq_of_number_field_ring_hom_lem (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) u'
  have h2 : aux_sym_8266.aux_decl_372 v = Height.logHeight₁ v' /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    aux_sym_8266.G.AuxNs3487.finrank_eq_of_number_field_ring_hom_lem (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) v'
  have h3 : aux_sym_8266.aux_decl_372 (u * v) = Height.logHeight₁ (u' * v') /
      (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) :=
    aux_sym_8266.G.AuxNs3487.finrank_eq_of_number_field_ring_hom_lem (algebraMap (adjoin ℚ ({u, v} : Set ℂ)) ℂ) (u' * v')
  have hd : (0 : ℝ) < (Module.finrank ℚ (adjoin ℚ ({u, v} : Set ℂ)) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') hd.le

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs42

namespace aux_sym_2662.AuxNs5951

theorem aux_lem_7027 : aux_sym_2662.AuxNs5951.complexDef_645 :=
  fun u v hu aux_sym_6589 => aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs42.le_of_complex_lem_94 u v hu aux_sym_6589

end aux_sym_2662.AuxNs5951
