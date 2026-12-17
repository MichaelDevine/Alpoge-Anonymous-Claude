module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace AuxNs3019


theorem eq_of_ring_hom_alg_hom_lem_5 {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {h_step_15318 : K ≃+* K} (hiso : ∀ x, ‖h_step_15318 x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (h_step_15318 x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (h_step_15318 : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have aux_sym_2099 := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← aux_sym_2099]
  unfold spectralValue
  congr 1
  funext n
  have aux_sym_8921 : (Polynomial.map (h_step_15318 : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (h_step_15318 : K →+* K)) h_step_15318.injective _
  simp only [spectralValueTerms, aux_sym_8921, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end AuxNs3019
