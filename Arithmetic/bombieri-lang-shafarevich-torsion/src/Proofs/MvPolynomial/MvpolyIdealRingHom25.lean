import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyIdealRingHomEq2

open MvPolynomial

namespace aux_sym_7646.E
open aux_sym_5841

theorem aux_lem_31690 : AuxStruct3 → AuxStruct338 → auxDef_12058 := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => aux_decl_184 fun x x0 hx => aux_sym_9145 o.aux_sym_5969 hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (aux_sym_14 G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := aux_sym_296 e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end aux_sym_7646.E
