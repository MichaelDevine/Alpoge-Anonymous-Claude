module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs922

def auxDef_5723 {R : Type*} [CommRing R] (a b : R) : R[X][X] ≃+* R[X][X] :=
  (mapEquiv (algEquivAevalXAddC a).toRingEquiv).trans (algEquivAevalXAddC (C b)).toRingEquiv

theorem eq_of_poly_lem_24 {R : Type*} [CommRing R] (a b : R) (G : R[X][X]) :
    auxDef_5723 a b G = (G.map (compRingHom (X + C a))).comp (X + C (C b)) := by
  have h : ((algEquivAevalXAddC a).toRingEquiv : R[X] →+* R[X]) = compRingHom (X + C a) := by
    refine RingHom.ext fun p => ?_
    simp [algEquivAevalXAddC_apply, comp_eq_aeval]
  simp [auxDef_5723, mapEquiv_apply, h, algEquivAevalXAddC_apply, comp_eq_aeval]

theorem alg_hom_complex_lem_21 (a : ℚ) :
    (mapRingHom (algebraMap ℚ ℂ)).comp (compRingHom (X + C a)) =
      (compRingHom (X + C (algebraMap ℚ ℂ a))).comp (mapRingHom (algebraMap ℚ ℂ)) := by
  refine RingHom.ext fun p => ?_
  simp [map_comp]

theorem aux_lem_12284 (G : ℚ[X][X]) (a b : ℚ) :
    (shift G a b).map (mapRingHom (algebraMap ℚ ℂ)) =
      auxDef_5723 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b) (G.map (mapRingHom (algebraMap ℚ ℂ))) := by
  rw [eq_of_poly_lem_24, shift, map_comp, map_map, alg_hom_complex_lem_21, ← map_map]
  simp

end AuxNs922

open AuxNs922 in
theorem aux_lem_3568 : AuxNs922 := by
  intro G a b hG
  unfold polyAlgHomComplexDef_2 at hG ⊢
  rw [aux_lem_12284]
  exact (MulEquiv.irreducible_iff (auxDef_5723 (algebraMap ℚ ℂ a) (algebraMap ℚ ℂ b))).2 hG

end aux_sym_5167.AuxNs6785.AuxStruct209
