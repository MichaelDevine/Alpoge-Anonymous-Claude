import Proofs.NumberField.NumberFieldPlaceMvpoly19

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.F

namespace AuxNs1327

theorem eq_of_mvpoly_ring_hom_lem_44 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : auxDef_426 (map f G) 0 1 = f (auxDef_426 G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [auxDef_426, auxDef_426, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem aux_eq_zero_lem_460 {F : Type} [Field F] [NumberField F] : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, house]

end AuxNs1327

open AuxNs1327 in
theorem aux_lem_12696 : AuxNs1327 := by
  intro hAC h_step_109 h_step_30612 F _ _ q G B' hq hG hsq aux_sym_3145 hB' h_step_36023
  obtain ⟨h_step_13919, h_step_35406⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h_step_44633 : auxDef_426 (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eq_of_mvpoly_ring_hom_lem_44]
    exact fun h => aux_sym_3145 (hinj (h.trans (map_zero _).symm))
  obtain ⟨aux_sym_8921, hsep⟩ := h_step_109 F q _ (hG.map _) hsq h_step_44633
  rw [h_step_35406] at aux_sym_8921 hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at aux_sym_8921
  refine h_step_30612 F q (mvpolyPolyAevalDef_5 G) B' hq aux_sym_8921 hsep hB' fun i => ?_
  rw [h_step_13919 i]
  split_ifs
  · exact h_step_36023 _
  · rw [aux_eq_zero_lem_460]; exact hB'

end aux_sym_5167.AuxNs477
