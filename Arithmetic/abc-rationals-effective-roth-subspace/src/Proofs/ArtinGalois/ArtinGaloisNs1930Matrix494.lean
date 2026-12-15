import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {R : Type} [CommRing R]

def matrixDef_494 (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem matrix_nat_deg_eq_lem_2 (g A : R[X][X]) (hg : g.Monic) : (matrixDef_494 g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem nat_deg_eq_lem_84 [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (matrixDef_494 g A hg).natDegree = g.natDegree := by
  rw [matrixDef_494, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem artin_galois_eq_zero_lem_718 {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (matrixDef_494 g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have witt_subspace_eq_zero_lem_174 : aeval (AdjoinRoot.mk g A) (matrixDef_494 g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, matrixDef_494, Matrix.aeval_self_charpoly]
  have h := congrArg φ witt_subspace_eq_zero_lem_174
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end ExplicitBounds.ArtinGaloisNs1930
