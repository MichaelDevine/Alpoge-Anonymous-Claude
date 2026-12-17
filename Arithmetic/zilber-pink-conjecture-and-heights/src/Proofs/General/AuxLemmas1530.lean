import Proofs.Matrix.MatrixRingHomComplex14
import Proofs.Matrix.MatrixLinearMapExists
import Proofs.Matrix.MatrixFinsetEq6
import Proofs.Matrix.MatrixSubmoduleLe
import Proofs.Matrix.MatrixFinrankComplex5

set_option autoImplicit false
namespace AuxNs5875.AuxNs3427
open aux_sym_6671 aux_sym_4729 aux_sym_4729.K
variable {F : ℕ → ℕ} (g : AuxStruct114 F)
include g
theorem aux_lem_32755 (pd : aux_sym_2902.AuxNs217) : auxDef_566 (aux_sym_8270 F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, aux_sym_3388.aux_lem_30134 (aux_lem_9167 h a b) (aux_sym_5 (aux_sym_6872 g a.1) (R + R) 99)⟩
theorem aux_sym_7690 (pd : aux_sym_2902.AuxNs217) (l1 : aux_sym_9078.AuxNs382) (aux_sym_3490 : aux_sym_9078.aux_sym_1764) (pt : aux_sym_2281.auxDef_2992) (on : aux_sym_2281.auxDef_3747) : auxDef_9637 (aux_sym_8270 F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := aux_decl_516 l1 aux_sym_3490 pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ aux_sym_8270 F R := (aux_sym_5 (aux_sym_10768 s.1) ((aux_sym_10768 s.1).aux_sym_326 74 + (aux_sym_10768 s.1).aux_sym_326 74) 75).trans (aux_sym_4136 g (n := 99) (by omega) R)
  have u := aux_sym_3388.aux_lem_30134 s (P.aux_le_lem_2368 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, aux_sym_3388.aux_lem_30134 u o, aux_sym_3388.aux_lem_30134 v o, aux_sym_3388.aux_lem_30134 (aux_lem_9167 p v u) w, fun i => aux_sym_3388.aux_lem_33514 (h i) o⟩
theorem aux_sym_9830 (aux_sym_10448 : AuxNs4685.auxDef_5249) (red : aux_sym_4729.auxDef_12687 F) : auxDef_9422 (aux_sym_8270 F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := aux_sym_10448 D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  aux_le_lem_10566 g c (fun U X k => (h U X k).1) red s u v w a d b e
end AuxNs5875.AuxNs3427
