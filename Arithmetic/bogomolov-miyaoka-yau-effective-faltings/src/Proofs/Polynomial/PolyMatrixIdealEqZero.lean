module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.PolyMatrixNs26
open Polynomial

variable {A : Type} [CommRing A] [IsDomain A]

theorem aux_eq_zero_lem_1607 {B : Type} [CommRing B] [Algebra A B] {d : ℕ}
    (b : Module.Basis (Fin d) A B) {x : B} (hx : IsNilpotent x) : x ^ d = 0 := by
  classical
  set M := Algebra.leftMulMatrix b x
  have hM : IsNilpotent M := hx.map (Algebra.leftMulMatrix b)
  have hc : M.charpoly = X ^ d := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
    rw [Fintype.card_fin] at h
    exact sub_eq_zero.mp (h.eq_zero)
  have h_step_34840 := Matrix.aeval_self_charpoly M
  rw [hc, map_pow, aeval_X] at h_step_34840
  apply Algebra.leftMulMatrix_injective b
  rw [map_pow, map_zero]
  exact h_step_34840

theorem poly_eq_zero_of_aeval_lem {W f : A[X]} (hW : W.Monic)
    (hf : ∀ (K : Type) [Field K] [Algebra A K] (θ : K), aeval θ W = 0 → aeval θ f = 0) :
    f ^ W.natDegree %ₘ W = 0 := by
  classical
  rw [modByMonic_eq_zero_iff_dvd hW, ← AdjoinRoot.mk_eq_zero, map_pow]
  apply aux_eq_zero_lem_1607 (AdjoinRoot.powerBasisAux' hW)
  rw [nilpotent_iff_mem_prime]
  intro P hP
  rw [← Ideal.algebraMap_residueField_eq_zero]
  have key := hf P.ResidueField (algebraMap (AdjoinRoot W) P.ResidueField (AdjoinRoot.root W)) (by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])
  rwa [aeval_algebraMap_apply, AdjoinRoot.aeval_eq] at key

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.PolyMatrixNs26
