import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.MatrixLinear.ArtinGaloisNs1262SubmoduleProdLe
set_option autoImplicit false

theorem CanonicalHeights.P.tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4 := fun _ _ _ _ _ L h =>
  ⟨CanonicalHeights.P.ArtinGaloisNs1262.combinatorics_graph_eq_lem_20 (L := L) (lw := CanonicalHeights.schemes_curves_eq_lem_2 L) (fun _ _ _ => rfl) h.ne h.add, fun k m => CanonicalHeights.P.ArtinGaloisNs1262.matrix_linear_mem_lem_1994 (L := L) (lw := CanonicalHeights.schemes_curves_eq_lem_2 L) (fun _ _ _ => rfl) h.ne h.add k m⟩
