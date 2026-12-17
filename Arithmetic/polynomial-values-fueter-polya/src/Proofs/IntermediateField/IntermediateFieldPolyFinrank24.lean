module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83

public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open Module Polynomial IntermediateField AuxNs3019.AuxNs6255

variable {K : Type} [Field K] [Algebra ℚ K]

private def aux_sym_1962 (s : K) (n : ℕ) : Submodule ℚ K where
  carrier := {f | ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    (s ∈ O → f ∈ O) ∧ (s ∉ O → f / s ^ n ∈ O)}
  add_mem' {f g} hf hg O hO := ⟨fun h => add_mem ((hf O hO).1 h) ((hg O hO).1 h),
    fun h => by rw [add_div]; exact add_mem ((hf O hO).2 h) ((hg O hO).2 h)⟩
  zero_mem' O _ := ⟨fun _ => zero_mem O, fun _ => by rw [zero_div]; exact zero_mem O⟩
  smul_mem' c f hf O hO := by
    simp only [Algebra.smul_def, mul_div_assoc]
    exact ⟨fun h => mul_mem (hO c) ((hf O hO).1 h), fun h => mul_mem (hO c) ((hf O hO).2 h)⟩

private lemma aux_iff_lem_690 (s f : K) (n : ℕ) : f ∈ aux_sym_1962 s n ↔ ∀ O : ValuationSubring K,
    (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ (s ∉ O ∧ f / s ^ n ∈ O) := by
  refine ⟨fun hf O hO => ?_, fun hf O hO => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · by_cases hs : s ∈ O
    · exact Or.inl ((hf O hO).1 hs)
    · exact Or.inr ⟨hs, (hf O hO).2 hs⟩
  · exact (hf O hO).resolve_right fun h => h.1 hs
  · rcases hf O hO with h | h
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem h (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) n)
    · exact h.2

private lemma aeval_mem_of_poly_lem_12 (s : K) (n : ℕ) (p : ℚ[X]) (hp : p ∈ degreeLT ℚ (n + 1)) :
    aeval s p ∈ aux_sym_1962 s n := by
  have hd : p.natDegree < n + 1 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      exact_mod_cast hp
  intro O hO
  rw [aeval_eq_sum_range' hd]
  refine ⟨fun hs => sum_mem fun i _ => ?_, fun hs => ?_⟩
  · rw [Algebra.smul_def]
    exact mul_mem (hO _) (pow_mem hs i)
  · have hs0 : s ≠ 0 := fun h => hs (h ▸ zero_mem O)
    rw [Finset.sum_div]
    refine sum_mem fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Algebra.smul_def, mul_div_assoc, div_eq_mul_inv, mul_comm (s ^ i), ← inv_pow_sub₀ hs0 hi]
    exact mul_mem (hO _) (pow_mem ((O.mem_or_inv_mem s).resolve_left hs) _)

private def linearMapDef_3 (s : K) (n : ℕ) : degreeLT ℚ (n + 1) →ₗ[ℚ] aux_sym_1962 s n :=
  LinearMap.codRestrict (aux_sym_1962 s n) ((aeval s).toLinearMap ∘ₗ (degreeLT ℚ (n + 1)).subtype)
    fun p => aeval_mem_of_poly_lem_12 s n p p.2

private lemma aux_injective_lem_393 {s : K} (hs : Transcendental ℚ s) (n : ℕ) : Function.Injective (linearMapDef_3 s n) := by
  intro p q h
  apply Subtype.ext
  exact transcendental_iff_injective.mp hs (congrArg Subtype.val h)

private lemma finrank_eq_lem_53 (n : ℕ) : finrank ℚ (degreeLT ℚ (n + 1)) = n + 1 := by
  rw [(degreeLTEquiv ℚ (n + 1)).finrank_eq, finrank_fin_fun]

private lemma aux_lem_10272 {s : K} (hK : AuxNs699 ℚ K) (hs : ℚ⟮s⟯ = ⊤) :
    Transcendental ℚ s := by
  obtain ⟨⟨t, ht, -⟩, aux_sym_446⟩ := hK
  intro halg
  obtain ⟨c, hc⟩ := aux_sym_446 s halg
  have hbot : ℚ⟮s⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have htop : t ∈ (⊥ : IntermediateField ℚ K) := hbot ▸ hs ▸ mem_top
  obtain ⟨d, rfl⟩ := mem_bot.mp htop
  exact ht (isAlgebraic_algebraMap d)

theorem aux_lem_10191 (aux_sym_2536 : finrankSubmoduleAlgHomDef) : auxDef_11734 := by
  intro K _ _ s hK hs
  have aux_sym_6778 := aux_lem_10272 hK hs
  obtain ⟨n₀, hn₀⟩ := aux_sym_2536 ℚ K hK s aux_sym_6778
  set n := max n₀ (aux_sym_2928 ℚ K) with hn
  have key := hn₀ n (le_max_left _ _) (aux_sym_1962 s n) fun f => aux_iff_lem_690 s f n
  rw [finrank_eq_one_iff_eq_top.mpr hs, mul_one] at key
  have hg : aux_sym_2928 ℚ K ≤ n := le_max_right _ _
  have hpos : 0 < finrank ℚ (aux_sym_1962 s n) := by omega
  have : FiniteDimensional ℚ (aux_sym_1962 s n) := Module.finite_of_finrank_pos hpos
  have hle := LinearMap.finrank_le_finrank_of_injective (aux_injective_lem_393 aux_sym_6778 n)
  rw [finrank_eq_lem_53] at hle
  omega

end AuxNs3019.AuxNs3895.aux_sym_309
