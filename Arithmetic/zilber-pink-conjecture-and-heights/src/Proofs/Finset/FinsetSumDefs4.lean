import Proofs.Finrank.FinrankSubringComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly146
import Proofs.Matrix.MatrixComplexEq12
import Proofs.Matrix.MatrixSubmoduleLinearMap107
import Proofs.Polynomial.PolyMatrixRingHom12
import Proofs.Polynomial.PolyMatrixDet65
import Proofs.Norm.NormLe3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly166
import Proofs.Polynomial.PolyMatrixDet80
import Proofs.Galois.GaloisNumberFieldMatrix32

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_5162 aux_sym_4729.Y
variable [aux_sym_703]
class aux_sym_10496 : Prop where
  env : ∀ S, primeComplexDef_17 S
  aux_sym_8430 : ∀ S, aux_sym_2639.mvpolyFinrankComplexDef_2 S
  aux_sym_7439 : aux_sym_2639.auxDef_11109
  ch : E.galoisNumberFieldFinrankDef_5
  hd : AuxNs242
  aux_sym_5827 : ringHomComplexCoeffDef_2
  gen : finrankSubringComplexDef
  hb : ∀ S, primeDef_28 S
  cn : AuxNs6639.AuxNs539
  aux_sym_6407 : AuxNs6639.auxDef_4563
  ce : AuxNs6639.auxDef_4012
namespace aux_sym_10325
theorem aux_lem_25888 (o : aux_sym_5162.matrixComplexCoeffDef_3) : matrixComplexCoeffDef := fun s a => aux_sym_68 9 (o s a) fun R b h => aux_sym_5200.aux_lem_5794 s R b h a
theorem aux_sym_4255 (o : aux_sym_5162.complexDef_83) : finrankRingHomSubringDef := fun s => aux_lem_2540 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := AuxNs4730.aux_le_lem_277 (AuxNs4730.aux_sym_3958 K.AuxNs366.aux_lem_6471 K.AuxNs366.aux_decl_372 aux_sym_816) s b (s.hH.2.1 ▸ h); ⟨c, a, r, AuxNs4961.up d, e⟩
theorem aux_lem_18154 (_ : aux_sym_5162.auxDef_12685) : mvpolyComplexCoeffDef_2 := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), AuxNs4730.aux_lem_24263 d J⟩
theorem aux_lem_1634 (_ : aux_sym_5162.intermediateFieldNumberFieldFinrankDef_30) : intermediateFieldNumberFieldFinrankDef_55 := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), AuxNs4730.aux_lem_24779 n⟩
theorem aux_sym_3546 (o : aux_sym_10863) : subringComplexDef_12 := fun n l H σ => aux_sym_68 9 (o n l H σ) fun R b h => AuxNs6154.aux_lem_20885 o n l H σ R b h.2.2
theorem aux_sym_153 (aux_sym_1524 : AuxNs5964.detNormAevalDef) : auxDef_5409 := fun D => .intro (aux_sym_10075 D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold aux_sym_10075 aux_sym_9789 aux_sym_801 AuxNs4390.K; infer_instance) (AuxNs5718.aux_sym_153 aux_sym_1524 D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end aux_sym_10325
end aux_sym_4729.AuxNs5718
