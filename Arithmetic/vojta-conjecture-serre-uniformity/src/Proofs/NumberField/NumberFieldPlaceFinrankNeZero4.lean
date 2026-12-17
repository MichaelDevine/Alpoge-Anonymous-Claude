import Proofs.NumberField.NumberFieldPlaceFinrankLe68
import Proofs.NumberField.NumberFieldPlaceProd

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem place_ne_zero_of_finrank_ideal_lem (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExpDef F) ^ finrank ℚ F) :
    ∃ m₀ u₁ aux_sym_2424 : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + aux_sym_2424 * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * finrankExpDef F ^ 2 ∧ w (aux_sym_2424 : F) ≤ finrankExpDef F * w (x : F) := by
  classical
  have hμ : 0 < finrankExpDef F := lt_of_lt_of_le two_pos aux_le_lem_6995
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have h_step_21675 : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := aux_lem_30585 F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * finrankExpDef F)
    h_step_21675 (fun _ => by positivity) (by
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
  obtain ⟨c, h_step_19795⟩ := aux_lem_1296 F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, h_step_19795 w⟩⟩
  have := (hb w).2
  have e : (3 * finrankExpDef F * (3 * finrankExpDef F)) = 9 * finrankExpDef F ^ 2 := by ring
  rw [e] at this
  exact this

end aux_sym_5167.aux_sym_10058
