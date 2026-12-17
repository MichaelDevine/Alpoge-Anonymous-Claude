import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {R : Type} [CommRing R]

def polyDef_107 (g A : R[X][X]) (hg : g.Monic) : R[X][X] :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)).charpoly

theorem poly_lem_92 (g A : R[X][X]) (hg : g.Monic) : (polyDef_107 g A hg).Monic := by
  exact Matrix.charpoly_monic _

theorem poly_eq_lem_84 [Nontrivial R] (g A : R[X][X]) (hg : g.Monic) :
    (polyDef_107 g A hg).natDegree = g.natDegree := by
  rw [polyDef_107, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rfl

theorem ring_hom_eval_eq_zero_of_poly_lem {S : Type} [CommRing S] (g A : R[X][X]) (hg : g.Monic)
    (ψ : R →+* S) (t y : S) (hy : g.eval₂ (eval₂RingHom ψ t) y = 0) :
    (polyDef_107 g A hg).eval₂ (eval₂RingHom ψ t) (A.eval₂ (eval₂RingHom ψ t) y) = 0 := by
  set φ : AdjoinRoot g →+* S := AdjoinRoot.lift (eval₂RingHom ψ t) y hy
  have hφ : φ.comp (algebraMap R[X] (AdjoinRoot g)) = eval₂RingHom ψ t :=
    AdjoinRoot.lift_comp_of hy
  have aux_sym_6647 : aeval (AdjoinRoot.mk g A) (polyDef_107 g A hg) = 0 := by
    apply (injective_iff_map_eq_zero
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis)).mp
      (Algebra.leftMulMatrix_injective _)
    rw [← Polynomial.aeval_algHom_apply, polyDef_107, Matrix.aeval_self_charpoly]
  have h := congrArg φ aux_sym_6647
  rw [aeval_def, Polynomial.hom_eval₂, hφ, map_zero] at h
  simpa [φ, AdjoinRoot.lift_mk] using h

end aux_sym_4781.AuxNs4211
