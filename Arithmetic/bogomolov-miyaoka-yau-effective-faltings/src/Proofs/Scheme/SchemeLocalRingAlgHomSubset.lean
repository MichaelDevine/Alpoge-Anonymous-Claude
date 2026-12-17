import Proofs.MvPolynomial.MvpolyAlgHomAeval4

namespace AuxNs4536

namespace AuxNs4989

open CategoryTheory AlgebraicGeometry

variable {K : aux_decl_563} {A : AuxNs6036 K}

theorem subset_of_alg_hom_lem_2 {Y Z : Set A.X.left} (hY : IsClosed Y) (aux_sym_5944 : IsClosed Z)
    (h : ∀ P : A.AuxStruct13 (algebraMap K aux_sym_335), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra h_step_38787
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨h_step_20570, h_step_48475⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, h_step_38787⟩
    (hY.isLocallyClosed.inter aux_sym_5944.isOpen_compl.isLocallyClosed)
  have hfin : IsFinite (A.X.left.fromSpecResidueField x ≫ A.X.hom) := by
    have : IsClosedImmersion (A.X.left.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ := Spec.preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom)
  have hψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  letI : Algebra K (A.X.left.residueField x) := ψ.hom.toAlgebra
  have : Module.Finite K (A.X.left.residueField x) := hψ
  let φ : A.X.left.residueField x →ₐ[K] aux_sym_335 := IsAlgClosed.lift
  let P : A.AuxStruct13 (algebraMap K aux_sym_335) :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ A.X.left.fromSpecResidueField x) (by
      change _ = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom),
        ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a)
  have hP : Set.range P.left ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    rw [← A.X.left.range_fromSpecResidueField x]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint aux_sym_335, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact h_step_48475 (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr h_step_20570)) ⟨p, rfl⟩)

end AuxNs4989

end AuxNs4536
