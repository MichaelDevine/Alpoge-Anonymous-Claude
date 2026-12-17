import Mathlib
import Proofs.NumberField.NumberFieldPlacePoly5
import Proofs.Polynomial.PolyFinsetMultisetNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Polynomial

namespace C

theorem aux_lem_26620 : AuxNs604.AuxStruct23.aux_sym_2359 := by
  intro L _ _ m aux_sym_1797 h_step_10452
  classical
  obtain ⟨⟨hfin, hcard⟩, h_step_23817⟩ := AuxNs604.aux_sym_2359 h_step_10452
  have aux_sym_8036 : aux_sym_1797 ≠ 0 := h_step_10452.1.ne_zero
  have hlc : aux_sym_1797.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 aux_sym_8036
  refine ⟨aux_sym_1797.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : aux_sym_1797.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.poly_coeff_iff_lem_6.mp le_rfl aux_sym_1797.natDegree).trans h_step_10452.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le aux_sym_1797.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx aux_sym_2720
    rw [Finset.mem_union, not_or] at hx
    have h_step_13788 : aux_sym_1797.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ auxDef_3113 aux_sym_1797 → (x, y) ∉ auxDef_3113 (derivative aux_sym_1797) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : aux_sym_347 aux_sym_1797 x ≠ 0 := C.ne_zero_of_poly_lem_3 h_step_10452 x
    have h_step_10179 : (↑(aux_sym_8060 aux_sym_1797 x) : Set L) = {y : L | (x, y) ∈ auxDef_3113 aux_sym_1797} := by
      ext y
      rw [Finset.mem_coe]
      unfold aux_sym_8060
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold aux_sym_347
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, h_step_10179]
    exact h_step_23817 x h_step_13788 aux_sym_2720 hno

end C

end AuxNs604
