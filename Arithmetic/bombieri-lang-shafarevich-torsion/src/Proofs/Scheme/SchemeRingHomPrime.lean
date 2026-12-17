import Proofs.Scheme.SchemeRingHomSubgroupDefs

namespace AuxNs1944.SchemeRingHomNs

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : AuxNs4256 F} {i : F →+* Ω}

noncomputable def aux_sym_7594 (ψ : aux_sym_34 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def aux_sym_47 (A : AuxNs4256 F) (ψ : aux_sym_34 (Set.range i)) : A.aux_sym_7939 i →* A.aux_sym_7939 i where
  toFun P := aux_sym_7594 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem aux_iff_lem_1669 (ψ : aux_sym_34 (Set.range i)) {P Q : A.aux_sym_7939 i} : AuxNs3684 ψ.1 P Q ↔ aux_sym_47 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end AuxNs1944.SchemeRingHomNs
