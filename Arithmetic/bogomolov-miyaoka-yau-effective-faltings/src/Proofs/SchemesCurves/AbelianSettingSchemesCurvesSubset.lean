import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708

namespace AbelianSetting

namespace SchemesCurvesNs708

open CategoryTheory AlgebraicGeometry

variable {K : Ground} {A : AbelianVariety K}

theorem schemes_curves_subset_of_closed_lem {Y Z : Set A.X.left} (hY : IsClosed Y) (IsConvexMeasureExistsPred82 : IsClosed Z)
    (h : ∀ P : A.CoreArithmeticNs62 (algebraMap K Algebraic2), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra h_step_hyp_43908
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨h_step_hyp_23250, h_step_hyp_54742⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, h_step_hyp_43908⟩
    (hY.isLocallyClosed.inter IsConvexMeasureExistsPred82.isOpen_compl.isLocallyClosed)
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
  let φ : A.X.left.residueField x →ₐ[K] Algebraic2 := IsAlgClosed.lift
  let P : A.CoreArithmeticNs62 (algebraMap K Algebraic2) :=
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
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint Algebraic2, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact h_step_hyp_54742 (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr h_step_hyp_23250)) ⟨p, rfl⟩)

end SchemesCurvesNs708

end AbelianSetting
