module
public import Proofs.WittVector.WittMvpolyRingHom8

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3732

theorem witt_mvpoly_of_prime_lem {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S] [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end AuxNs3732

theorem aux_lem_19734 : AuxNs3732 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [auxDef_10120, matrixDef_263, aux_sym_6310.aux_sym_47, aux_sym_6310.aux_sym_2745, Matrix.mulVec, dotProduct, aux_sym_3628.map, Fin.sum_univ_two]
  · simp [auxDef_10120, matrixDef_263, aux_sym_6310.aux_sym_47, aux_sym_6310.aux_sym_2745, Matrix.mulVec, dotProduct, aux_sym_3628.map, Fin.sum_univ_two,
      AuxNs3732.witt_mvpoly_of_prime_lem]
    ring

end aux_sym_5167.AuxNs477.AuxNs306
