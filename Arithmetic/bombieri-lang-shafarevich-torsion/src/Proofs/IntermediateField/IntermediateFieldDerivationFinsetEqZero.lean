module
public import Proofs.Derivation.DerivationMvpolyLog

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303

namespace AuxNs5291

variable {K : Type} [Field K] [CharZero K]

theorem eq_zero_of_intermediate_field_derivation_lem_6 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_eq_lem_245 {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end AuxNs5291

open AuxNs5291 in
theorem aux_lem_12644 : AuxNs5291 := by
  intro h_step_14043 F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (h_step_14043 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sum_eq_lem_245, eq_zero_of_intermediate_field_derivation_lem_6 d hx]
    simp [eq_zero_of_intermediate_field_derivation_lem_6 _ hx]
  · rw [Derivation.sub_apply, sum_eq_lem_245]
    simp [𝒢.dual]

end aux_sym_5167.V.AuxNs1303
