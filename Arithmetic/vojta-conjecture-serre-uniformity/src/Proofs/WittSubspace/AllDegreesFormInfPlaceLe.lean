import Proofs.WittSubspace.AllDegreesFormFinrankLe222
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem inf_place_le_of_ideal_norm_ideal_lem (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExpDef_4 F) ^ finrank ℚ F) :
    ∃ m₀ u₁ tensorLiouvilleDef_56 : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + tensorLiouvilleDef_56 * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * finrankExpDef_4 F ^ 2 ∧ w (tensorLiouvilleDef_56 : F) ≤ finrankExpDef_4 F * w (x : F) := by
  classical
  have hμ : 0 < finrankExpDef_4 F := lt_of_lt_of_le two_pos finrank_le_lem_222
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have h_finite_hyp_74 : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := core_arithmetic_eq_lem_23668 F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * finrankExpDef_4 F)
    h_finite_hyp_74 (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, h_step_hyp_22396⟩ := witt_subspace_ne_zero_lem_8 F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, h_step_hyp_22396 w⟩⟩
  have := (hb w).2
  have e : (3 * finrankExpDef_4 F * (3 * finrankExpDef_4 F)) = 9 * finrankExpDef_4 F ^ 2 := by ring
  rw [e] at this
  exact this

end Arithmetic2.AllDegreesForm
