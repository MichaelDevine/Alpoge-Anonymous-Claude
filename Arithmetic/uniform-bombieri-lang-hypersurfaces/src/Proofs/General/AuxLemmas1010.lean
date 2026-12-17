import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq49
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs2186.AuxNs5740.Y
open AuxNs5378 AuxNs2186.W
theorem aux_decl_299 (aux_sym_1303 : AuxNs2186.Y.AuxNs383) (aux_sym_5331 : AuxNs5378.auxDef_4762) (h_step_40174 : AuxNs5378.mvpolyIdealOptionDef) (ids : AuxNs5378.auxDef_7507) (aux_sym_9054 : aux_sym_9017.AuxNs5791) : AuxNs2186.Y.aux_sym_4504 := by
  obtain ⟨C, hC, aux_sym_1303⟩ := aux_sym_1303
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := aux_sym_5701.aux_sym_387 (k := 19) (AuxNs2186.AuxNs5879.W.aux_sym_9453 40 (g + g)) (.add (j := 0) (x := g) .aux_decl_256 .aux_decl_256)
    exact (aux_sym_5701.aux_sym_387 (AuxNs2186.AuxNs5879.W.aux_sym_9453 4 _) (.add (.aux_sym_387 (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (aux_le_lem_2112 _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := aux_sym_2393
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, aux_sym_6438, i, h⟩ := aux_decl_200 ids aux_sym_9054 s gt nb e
    obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_sym_62 aux_sym_5331 h_step_40174 (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => aux_sym_838 y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, aux_sym_2616, aux_sym_9157⟩ := aux_sym_1319 g
    choose y' hy using fun i => aux_sym_2616 _ (m (e i))
    refine (aux_sym_1303 _ E _ (s.1.trans l) _ x T a1 a2 a3 aux_sym_6438 F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := AuxNs6474.aux_lem_9357 (le_self_add (b := U 40 (g + g))) (AuxNs6474.aux_sym_9507.aux_sym_5391 φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := aux_sym_9157 (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end AuxNs2186.AuxNs5740.Y
