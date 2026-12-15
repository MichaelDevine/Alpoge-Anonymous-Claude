module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section
namespace Arithmetic2.CompleteVarieties.ArtinGaloisNs438

theorem core_arithmetic_eq_lem_19780 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n : ℕ}
    {τ : Fin n → K} {b : ι → K} {c e : ℕ} {q f x : K} (hq : IsValLePred22 k τ c q)
    (hqb : ∀ i, IsValLePred22 k τ c (q * b i)) (h_ideal_hyp_46 : IsValLePred22 k τ c (q * x))
    (hf : IsValLePred22 k b e f) : IsValLePred22 k τ (c * (e + 1)) (q ^ (e + 1) * f * x) := by
  intro O hk B hB hτ
  have hq' := hq O hk B hB hτ
  have h_eq_hyp_3296 := h_ideal_hyp_46 O hk B hB hτ
  obtain ⟨B', h_le_hyp_1064, h_step_hyp_44896, h_step_hyp_8344⟩ : ∃ B', 1 ≤ B' ∧ (∀ i, O.valuation (b i) ≤ B') ∧
      O.valuation q * B' ≤ B ^ c := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, le_rfl, fun i => isEmptyElim i, by rw [mul_one]; exact hq'⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (b i)
      refine ⟨max 1 (O.valuation (b i₀)), le_max_left _ _, fun i => (hi₀ i).trans (le_max_right _ _), ?_⟩
      rcases le_total 1 (O.valuation (b i₀)) with h | h
      · rw [max_eq_right h, ← map_mul]
        exact hqb i₀ O hk B hB hτ
      · rw [max_eq_left h, mul_one]
        exact hq'
  have hf' : O.valuation f ≤ B' ^ e := hf O hk B' h_le_hyp_1064 h_step_hyp_44896
  calc O.valuation (q ^ (e + 1) * f * x)
      = O.valuation q ^ e * O.valuation f * O.valuation (q * x) := by
        rw [map_mul, map_mul, map_pow, map_mul, pow_succ]; ac_rfl
    _ ≤ O.valuation q ^ e * B' ^ e * B ^ c := by gcongr
    _ = (O.valuation q * B') ^ e * B ^ c := by rw [mul_pow]
    _ ≤ (B ^ c) ^ e * B ^ c := by gcongr
    _ = B ^ (c * (e + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]

end Arithmetic2.CompleteVarieties.ArtinGaloisNs438
