import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790.CoreArithmeticNs2384

variable {p : ℕ} [Fact p.Prime]

instance h_step_hyp_39050 : IsAlgClosure ℚ AlgebraicNumbers := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance h_galois_hyp_2 : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers

noncomputable def artinGaloisDef_258 : RingAut AlgebraicNumbers →* (AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem abs_le_lem_580 (S : Finset AlgebraicNumbers) : ∃ (L : AlgClosureLoc10) (_ : FiniteDimensional ℚ L)
    (r : RingAut AlgebraicNumbers →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L), (r g y : AlgebraicNumbers) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set AlgebraicNumbers)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance, (AlgEquiv.restrictNormalHom L).comp artinGaloisDef_258,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set AlgebraicNumbers) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem artin_galois_exists_lem_68 (S : Finset AlgebraicNumbers) (g : RingAut AlgebraicNumbers) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := abs_le_lem_580 S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end ArtinGaloisNs790.CoreArithmeticNs2384
