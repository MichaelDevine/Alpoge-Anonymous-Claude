module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

namespace Arithmetic2.Deduction.BinaryValues

namespace CoreArithmeticNs1812

theorem artin_galois_mem_lem_6 (f : BinaryPolynomial) (z : ℤ × ℤ) : val (-f) z = -val f z := by
  simp [val, ev]

theorem core_arithmetic_eq_lem_20796 {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (h : IsAbsEqZeroPred28 f S) : IsAbsEqZeroPred28 (-f) S := by
  obtain ⟨H, δ, C, hH, hδ, hb⟩ := h
  refine ⟨H, δ, C, hH, hδ, fun N hN T hT => hb N hN T fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT z hz
  exact ⟨h1, h2, by simpa [artin_galois_mem_lem_6] using h3⟩

end CoreArithmeticNs1812

open CoreArithmeticNs1812 in
theorem core_arithmetic_eq_lem_24538 : IsPolynomialRingsEqPred360 := by
  intro hW h_eq_hyp_8192 h_ne_zero_hyp_828 h_step_hyp_6162 h_ne_zero_hyp_1238 h_mem_hyp_3310 h_le_hyp_9956 f hf
  obtain ⟨hmaps, hinj, hsurj⟩ := hf
  have hInj : Function.Injective (val f) := fun a b h => hinj (Set.mem_univ a) (Set.mem_univ b) h
  have hpre : ∀ m : ℤ, ∃ z, val f z = m := fun m => by
    obtain ⟨z, -, hz⟩ := hsurj ⟨m, rfl⟩
    exact ⟨z, hz⟩
  rcases hW f with hS | hL | hT | ⟨hQ, -⟩
  · obtain ⟨L, n₀, hL⟩ := h_eq_hyp_8192 f Set.univ (Or.inr rfl) hS fun n => by
      obtain ⟨z, hz⟩ := hpre n
      exact ⟨z, Set.mem_univ _, by simpa using hz⟩
    obtain ⟨L', n₁, hL'⟩ := h_eq_hyp_8192 (-f) Set.univ (Or.inr rfl) (core_arithmetic_eq_lem_20796 hS) fun n => by
      obtain ⟨z, hz⟩ := hpre (-n)
      exact ⟨z, Set.mem_univ _, by simp [artin_galois_mem_lem_6, hz]⟩
    choose pt matrix_linear_exists_lem_288 using hpre
    obtain ⟨x, y, hxy⟩ := h_ne_zero_hyp_828 (L ∪ L' ∪ (Finset.Ioo (-(n₁ : ℤ)) n₀).image
      fun m => (Polynomial.C ((pt m).1 : ℚ), Polynomial.C ((pt m).2 : ℚ)))
    obtain ⟨m, hm⟩ := hmaps (Set.mem_univ ((x : ℤ), (y : ℤ)))
    by_cases h0 : (n₀ : ℤ) ≤ m
    · obtain ⟨l, hl, z, -, hz, h_log_norm_hyp_2⟩ := hL m.toNat (by omega)
      have e : ((m.toNat : ℕ) : ℚ) = m := by
        rw [show ((m.toNat : ℕ) : ℚ) = ((m.toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
      have h_norm_sum_le_hyp_2 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_norm_sum_le_hyp_2
      exact hxy l (by simp [hl]) _ (by simpa using h_log_norm_hyp_2)
    by_cases h1 : m ≤ -(n₁ : ℤ)
    · obtain ⟨l, hl, z, -, hz, h_log_norm_hyp_2⟩ := hL' (-m).toNat (by omega)
      have e : (((-m).toNat : ℕ) : ℚ) = -m := by
        rw [show (((-m).toNat : ℕ) : ℚ) = (((-m).toNat : ℤ) : ℚ) by norm_cast,
          Int.toNat_of_nonneg (by omega)]
        push_cast
        ring
      rw [artin_galois_mem_lem_6] at hz
      have h_norm_sum_le_hyp_2 : z = ((x : ℤ), (y : ℤ)) := hInj (by linarith)
      subst h_norm_sum_le_hyp_2
      exact hxy l (by simp [hl]) _ (by simpa using h_log_norm_hyp_2)
    · have hp : pt m = ((x : ℤ), (y : ℤ)) := hInj (by rw [matrix_linear_exists_lem_288, hm])
      refine hxy _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)) 0 ?_
      simp [hp]
  · exact h_step_hyp_6162 f Set.univ hL fun a _ b _ h => hInj h
  · obtain ⟨n, hn⟩ := h_le_hyp_9956 f (h_mem_hyp_3310 f hT)
    obtain ⟨z, hz⟩ := hpre n
    exact hn ⟨z, by simpa using hz⟩
  · exact h_ne_zero_hyp_1238 f hQ hInj

end Arithmetic2.Deduction.BinaryValues
