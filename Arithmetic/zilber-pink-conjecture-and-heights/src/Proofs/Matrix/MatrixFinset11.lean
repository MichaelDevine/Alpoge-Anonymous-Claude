import Proofs.Matrix.MatrixDetSubmoduleEq51
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetFinset23
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.Matrix.MatrixMod31
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_532
open Matrix Finset aux_sym_6671.L
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_11009 Pair matrixDef_334 aux_sym_8415 aux_sym_2678)
open aux_sym_10278 (aux_sym_3395 AuxNs2478 AuxStruct249 MatrixStruct4 aux_sym_9701 aux_sym_4416 AuxNs4985 AuxNs882)
open aux_sym_10278.A aux_sym_6529 aux_sym_6529.aux_sym_7990
open aux_sym_6529.AuxStruct26 hiding M
set_option maxHeartbeats 1000000 in
theorem aux_lem_13360 (pos : auxDef_2938) (ld : AuxNs4862) : AuxNs1328 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ aux_sym_2758 hc U n => .up (.aux_sym_1392 (j := 23) (aux_lem_17998 pos (AuxNs4862.aux_sym_6542 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ aux_sym_2758 hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, aux_sym_9858, aux_sym_4813, _, aux_sym_6329, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, aux_sym_8753, aux_sym_10939⟩, aux_sym_7584⟩ => aux_lem_32038 aux_sym_4729.B.AuxNs3076.Q.aux_sym_378 pos (AuxNs4862.aux_sym_6542 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b aux_sym_7584 aux_sym_9858
    (aux_sym_4729.aux_sym_10314.AuxNs1994.aux_sym_120 s1).1 (fun k => aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 (aux_sym_4813 k)) (aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 aux_sym_6329) (aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 p1) (aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 p2) d σ₀ cut σ₁ aux_sym_2758 hc
    ⟨U, aux_sym_4729.aux_sym_10314.iff_of_matrix_lem_23.1 u1, Ψ, fun i j => aux_sym_4729.aux_sym_10314.AuxNs1994.aux_sym_2248 (aux_sym_8753 i j) l, aux_sym_10939⟩)
end aux_sym_6671.aux_sym_532
