import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790.ArtinGaloisNs2322

open NumberField Module IntermediateField

noncomputable def artinGaloisDef_258 (k : AlgClosureLoc10) : CoreArithmeticNs92 k →* (AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem inj_eq_lem_360 (k : AlgClosureLoc10) : Function.Injective (artinGaloisDef_258 k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem artin_galois_eq_lem_4354 (k : AlgClosureLoc10) : (artinGaloisDef_258 k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem artin_galois_eq_lem_10526 {k : AlgClosureLoc10} [NumberField k] {N : Subgroup (CoreArithmeticNs92 k)} (hN : IsArtinGaloisExistsPred498 N) :
    (fixedField (N.map (artinGaloisDef_258 k))).fixingSubgroup = N.map (artinGaloisDef_258 k) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set AlgebraicNumbers)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set AlgebraicNumbers)).fixingSubgroup ≤ N.map (artinGaloisDef_258 k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (artinGaloisDef_258 k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end ArtinGaloisNs790.ArtinGaloisNs2322
