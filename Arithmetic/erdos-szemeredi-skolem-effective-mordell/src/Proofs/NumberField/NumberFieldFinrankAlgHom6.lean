module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88
public import Proofs.NumberField.NumberFieldPlaceFinrank44
public import Proofs.NumberField.NumberFieldPlaceFinrankEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem aux_sym_188 : AuxNs2800 := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, h_step_26621, hnorm, hsurj, hsum⟩ := AuxNs2800.NumberFieldPlaceNs5.finrank_alg_hom_le_lem_4 K' K
  have aux_sym_8921 : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have aux_sym_5417 : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ aux_sym_4393 p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [aux_decl_372, hφ, AuxNs2800.NumberFieldPlaceNs31.finrank_alg_hom_eq_lem_22, aux_sym_8921]
    field_simp
  · have h1 : ∑ p ∈ S.image u, aux_sym_4393 p ≤ ∑ q ∈ S, aux_sym_4393 q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => aux_sym_5417 p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [aux_sym_5417 (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, aux_sym_4393 p := Finset.sum_nonneg fun p _ => aux_sym_5417 p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (aux_sym_61 p x) : ℝ) * aux_sym_4393 p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (aux_sym_5417 p)
    have h_step_12338 : ∀ q ∈ S, (max 0 (aux_sym_61 q (φ x)) : ℝ) * aux_sym_4393 q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, h_step_26621, hnorm]
      have hm : max 0 ((e q : ℝ) * aux_sym_61 (u q) x) = e q * max 0 (aux_sym_61 (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have h_step_7688 : ∑ q ∈ S, (max 0 (aux_sym_61 q (φ x)) : ℝ) * aux_sym_4393 q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl h_step_12338,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have h_step_23817 : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl h_step_23817, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [aux_sym_8921, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (aux_sym_61 q (φ x)) : ℝ) * aux_sym_4393 q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right h_step_7688 hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, h_step_26621] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end AuxNs3019.AuxNs6261
