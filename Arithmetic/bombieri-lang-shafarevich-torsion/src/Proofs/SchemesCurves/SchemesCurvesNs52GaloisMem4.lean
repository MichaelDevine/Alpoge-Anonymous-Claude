import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602

namespace ArtinGaloisNs790.SchemesCurvesNs52

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : SchemesCurvesNs602 F} {i : F →+* Ω}

noncomputable def galois_mem_lem_4 (ψ : ConvexMeasureConeNs2 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def arithmeticAction (A : SchemesCurvesNs602 F) (ψ : ConvexMeasureConeNs2 (Set.range i)) : A.PolynomialRingsNs1702 i →* A.PolynomialRingsNs1702 i where
  toFun P := galois_mem_lem_4 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem prime_iff_lem_42 (ψ : ConvexMeasureConeNs2 (Set.range i)) {P Q : A.PolynomialRingsNs1702 i} : ConvexMeasureNs1152 ψ.1 P Q ↔ arithmeticAction A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end ArtinGaloisNs790.SchemesCurvesNs52
