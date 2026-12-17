module
public import Proofs.Polynomial.PolyMatrixAlgHom6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs4842

theorem of_poly_ring_hom_lem_9 {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r) (p : R[X]) (h : IsUnit (p.map f)) :
    IsUnit p := by
  obtain ⟨s, hs, hps⟩ := Polynomial.isUnit_iff.mp h
  have aux_sym_8921 : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p, ← hps, natDegree_C]
  rw [eq_C_of_natDegree_eq_zero aux_sym_8921, isUnit_C]
  apply hu
  have hcoeff := congrArg (coeff · 0) hps
  simp only [coeff_C_zero, coeff_map] at hcoeff
  rwa [← hcoeff]

theorem of_alg_hom_complex_lem_9 (r : ℚ) (h : IsUnit (algebraMap ℚ ℂ r)) : IsUnit r :=
  isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at h

theorem alg_hom_complex_lem_16 : IsLocalHom (mapRingHom (mapRingHom (algebraMap ℚ ℂ))) where
  map_nonunit p h := of_poly_ring_hom_lem_9 _ (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
    (of_poly_ring_hom_lem_9 _ (algebraMap ℚ ℂ).injective of_alg_hom_complex_lem_9) p h

end AuxNs4842

theorem aux_lem_24386 : AuxNs4842 := fun G hG => by
  have := AuxNs4842.alg_hom_complex_lem_16
  exact Irreducible.of_map (f := mapRingHom (mapRingHom (algebraMap ℚ ℂ))) hG

end aux_sym_5167.AuxNs6785.AuxStruct209
