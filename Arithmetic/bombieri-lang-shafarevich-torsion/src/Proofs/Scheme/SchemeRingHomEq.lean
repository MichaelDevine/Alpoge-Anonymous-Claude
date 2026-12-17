import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372.AuxNs335

open AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj

theorem aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : schemeRingHomDef_27 g ≫ schemeRingHomDef_27 f = schemeRingHomDef_27 (g.comp f) := by
  simp only [schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem eq_of_ring_hom_lem_393 {A : AuxNs4256 K} {i : K →+* R} (P : aux_sym_3628 A i) : P.aux_decl_92 ≫ A.X.hom = schemeRingHomDef_27 i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : AuxStruct297}
end AuxNs372.AuxNs335
