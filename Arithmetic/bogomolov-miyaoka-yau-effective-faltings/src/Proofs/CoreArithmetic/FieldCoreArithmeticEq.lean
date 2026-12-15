import Proofs.ArtinGalois.FieldArtinGaloisExists

noncomputable section

namespace Arithmetic2.MilnorWood.Field

theorem core_arithmetic_eq_lem_266 {R L M : Type} [CommRing R] [Field L] [Field M] (ρ : R →+* L) [IsDedekindDomain ρ.range]
    (h_eq_hyp_7502 : ∀ y : L, ∃ a b, ρ b ≠ 0 ∧ y = ρ a / ρ b) (E : R →+* M) (det_exists_lem_30 : ∀ f, ρ f = 0 → E f = 0) (s : R)
    (hs : E s ≠ 0) (hs' : ∀ r, E s * E r ≠ 1) : ∃ j : L →+* M, ∀ f, j (ρ f) = E f := by
  obtain ⟨E', h_exp_le_hyp_114⟩ : ∃ E' : ρ.range →+* M, ∀ f, E' (ρ.rangeRestrict f) = E f :=
    ⟨ρ.rangeRestrict.liftOfSurjective ρ.rangeRestrict_surjective ⟨E, fun f hf => det_exists_lem_30 f (congrArg Subtype.val hf)⟩,
      fun f => RingHom.liftOfRightInverse_comp_apply _ _ _ _ f⟩
  have hinj : Function.Injective E' := (RingHom.injective_iff_ker_eq_bot _).2 <| not_not.1 fun h => by
    obtain ⟨y, i, hi, e⟩ := ((RingHom.ker_isPrime E').isMaximal h).exists_inv
      (show ρ.rangeRestrict s ∉ _ from fun h => hs ((h_exp_le_hyp_114 s).symm.trans h))
    obtain ⟨r, rfl⟩ := ρ.rangeRestrict_surjective y
    exact hs' r (by simpa [h_exp_le_hyp_114, RingHom.mem_ker.1 hi, mul_comm] using congrArg E' e)
  have := IsFractionRing.of_field ρ.range L fun y =>
    let ⟨a, b, _, e⟩ := h_eq_hyp_7502 y; ⟨ρ.rangeRestrict a, ρ.rangeRestrict b, e⟩
  exact ⟨IsFractionRing.lift hinj, fun f => (IsFractionRing.lift_algebraMap hinj (ρ.rangeRestrict f)).trans (h_exp_le_hyp_114 f)⟩

end Arithmetic2.MilnorWood.Field
