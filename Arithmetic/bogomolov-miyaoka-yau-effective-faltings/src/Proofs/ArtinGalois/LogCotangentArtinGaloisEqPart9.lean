module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CoreArithmeticNs2600
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_74 {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : Specialises w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := mvpoly_poly_exists_of_coeff_lem_2 q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem polynomial_rings_eq_lem_3426 {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : Specialises c W) (h₂ : Specialises W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let h_eq_hyp_2088 : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.range
  let f : MvPolynomial γ ℚ →+* T := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.rangeRestrict.toRingHom
  have hf : Function.Surjective f := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.rangeRestrict_surjective
  have det_exists_lem_30 : RingHom.ker f ≤ RingHom.ker h_eq_hyp_2088.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact artin_galois_eq_zero_of_mvpoly_poly_lem_74 h₁ q (congrArg Subtype.val hq)
  let h_eq_hyp_6376 : T →+* L := f.liftOfSurjective hf ⟨h_eq_hyp_2088.toRingHom, det_exists_lem_30⟩
  have h_step_hyp_51394 : ∀ q, h_eq_hyp_6376 (f q) = h_eq_hyp_2088 q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective h_eq_hyp_6376 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [h_step_hyp_51394] at ht
    exact Subtype.ext (artin_galois_eq_zero_of_mvpoly_poly_lem_74 h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, linear_recurrence_eq_zero_of_submodule_matrix_lem_4]
  rw [hj, IsFractionRing.lift_algebraMap, h_step_hyp_51394]
  simp [h_eq_hyp_2088]

end CoreArithmeticNs2600
end Corollaries.LogCotangent
