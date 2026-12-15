module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm

namespace ArtinGaloisNs2406

variable {K : Type} [Field K] [CharZero K]

theorem artin_galois_eq_zero_lem_356 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_mem_lem_590 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end ArtinGaloisNs2406

open ArtinGaloisNs2406 in
theorem artin_galois_eq_lem_3918 : ArtinGaloisNs2406 := by
  intro h_step_hyp_15928 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (h_step_hyp_15928 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sum_mem_lem_590, artin_galois_eq_zero_lem_356 d hx]
    simp [artin_galois_eq_zero_lem_356 _ hx]
  · rw [Derivation.sub_apply, sum_mem_lem_590]
    simp [𝒢.dual]

end Arithmetic2.V.SharpForm
