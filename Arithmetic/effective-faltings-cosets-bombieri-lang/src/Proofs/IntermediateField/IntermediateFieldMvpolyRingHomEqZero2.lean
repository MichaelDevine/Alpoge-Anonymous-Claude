module
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomNeZero3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs4442
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aeval_eq_zero_of_mvpoly_lem_31 {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : AuxNs3351 w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := aux_lem_5597 q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem ring_hom_eq_lem_62 {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : AuxNs3351 c W) (h₂ : AuxNs3351 W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let aux_sym_3081 : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let h_step_11895 : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := aux_sym_3081.range
  let f : MvPolynomial γ ℚ →+* T := aux_sym_3081.rangeRestrict.toRingHom
  have hf : Function.Surjective f := aux_sym_3081.rangeRestrict_surjective
  have aux_sym_5181 : RingHom.ker f ≤ RingHom.ker h_step_11895.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact aeval_eq_zero_of_mvpoly_lem_31 h₁ q (congrArg Subtype.val hq)
  let h_step_36782 : T →+* L := f.liftOfSurjective hf ⟨h_step_11895.toRingHom, aux_sym_5181⟩
  have h_step_45523 : ∀ q, h_step_36782 (f q) = h_step_11895 q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective h_step_36782 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [h_step_45523] at ht
    exact Subtype.ext (aeval_eq_zero_of_mvpoly_lem_31 h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, aux_sym_3081]
  rw [hj, IsFractionRing.lift_algebraMap, h_step_45523]
  simp [h_step_11895]

end AuxNs4442
end AuxNs3019.AuxNs3294
