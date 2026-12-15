module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace Corollaries


theorem core_arithmetic_eq_of_norm_lem_2 {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {h_step_hyp_17352 : K ≃+* K} (hiso : ∀ x, ‖h_step_hyp_17352 x‖ = ‖x‖)
    (σ' : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hσ' : ∀ x, σ' (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (h_step_hyp_17352 x))
    (z : AlgebraicClosure K) :
    spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z := by
  have hcomp : (algebraMap K (AlgebraicClosure K)).comp (h_step_hyp_17352 : K →+* K) =
      (σ' : AlgebraicClosure K →+* AlgebraicClosure K).comp (algebraMap K (AlgebraicClosure K)) := by
    ext x
    exact (hσ' x).symm
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.map_eq_of_equiv_equiv hcomp z
  unfold spectralNorm
  rw [← artin_galois_exists_of_submodule_matrix_lem]
  unfold spectralValue
  congr 1
  funext n
  have IsPolyCoeffNatDegLePred6 : (Polynomial.map (h_step_hyp_17352 : K →+* K) (minpoly K z)).natDegree = (minpoly K z).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := (h_step_hyp_17352 : K →+* K)) h_step_hyp_17352.injective _
  simp only [spectralValueTerms, IsPolyCoeffNatDegLePred6, Polynomial.coeff_map, RingEquiv.coe_toRingHom, hiso]

end Corollaries
