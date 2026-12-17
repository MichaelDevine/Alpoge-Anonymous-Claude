module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs1167

theorem aux_lem_25647 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n : ℕ}
    {τ : Fin n → K} {b : ι → K} {c e : ℕ} {q f x : K} (hq : algHomDef_203 k τ c q)
    (hqb : ∀ i, algHomDef_203 k τ c (q * b i)) (h_step_14307 : algHomDef_203 k τ c (q * x))
    (hf : algHomDef_203 k b e f) : algHomDef_203 k τ (c * (e + 1)) (q ^ (e + 1) * f * x) := by
  intro O hk B hB hτ
  have hq' := hq O hk B hB hτ
  have h_step_18848 := h_step_14307 O hk B hB hτ
  obtain ⟨B', h_step_3847, h_step_39638, h_step_7334⟩ : ∃ B', 1 ≤ B' ∧ (∀ i, O.valuation (b i) ≤ B') ∧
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
  have hf' : O.valuation f ≤ B' ^ e := hf O hk B' h_step_3847 h_step_39638
  calc O.valuation (q ^ (e + 1) * f * x)
      = O.valuation q ^ e * O.valuation f * O.valuation (q * x) := by
        rw [map_mul, map_mul, map_pow, map_mul, pow_succ]; ac_rfl
    _ ≤ O.valuation q ^ e * B' ^ e * B ^ c := by gcongr
    _ = (O.valuation q * B') ^ e * B ^ c := by rw [mul_pow]
    _ ≤ (B ^ c) ^ e * B ^ c := by gcongr
    _ = B ^ (c * (e + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]

end aux_sym_5167.AuxNs416.AuxNs1167
