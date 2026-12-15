module
public import Proofs.PolynomialRings.CoreArithmeticNs2430CombinatoricsGraphNs722

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

namespace CoreArithmeticNs478

def coreArithmeticDef_1192 {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem core_arithmetic_eq_lem_2732 {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    coreArithmeticDef_1192 a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [coreArithmeticDef_1192, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem core_arithmetic_eq_lem_18296 (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem witt_subspace_eq_of_coeff_lem_6 (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      coreArithmeticDef_1192 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [core_arithmetic_eq_lem_2732, shift, map_comp, map_map, core_arithmetic_eq_lem_18296, ← map_map]
  simp

end CoreArithmeticNs478

open CoreArithmeticNs478 in
theorem core_arithmetic_eq_lem_2656 : CoreArithmeticNs478 := by
  intro G a b hG
  unfold IsIrredEqPred at hG ⊢
  rw [witt_subspace_eq_of_coeff_lem_6]
  exact (MulEquiv.irreducible_iff (coreArithmeticDef_1192 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
