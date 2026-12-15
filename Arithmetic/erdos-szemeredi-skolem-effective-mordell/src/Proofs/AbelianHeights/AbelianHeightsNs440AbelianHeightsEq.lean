module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs440
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem abelian_heights_eq_of_prime_spectrum_lem_26 {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : combinatoricsGraphDef_30 P n' a = combinatoricsGraphDef_30 P n' a') : combinatoricsGraphDef_30 P n a = combinatoricsGraphDef_30 P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q n a a' hq]
    have h' := congrFun h q
    rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q n' a a' hq] at h'
    exact AbelianHeightsNs542.abs_ne_zero_lem_180 q (hn q) h'
  · simp [combinatoricsGraphDef_30, hq]

theorem abelian_heights_prop_of_prime_spectrum_lem_28 (σ : MatrixLinearStateNs K) (hσ : σ.CoreArithmeticModelNs P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (coeff_ne_zero_of_val_lem : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : MatrixLinearStateNs K).CoreArithmeticModelNs P A C := by
  obtain ⟨hsub, _, hF, hF₂, h_step_hyp_11274⟩ := hσ
  refine ⟨hA.trans hsub, coeff_ne_zero_of_val_lem, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact h_step_hyp_11274 a (hA ha) a' (hA ha') c hc (abelian_heights_eq_of_prime_spectrum_lem_26 P hn h)

theorem abelian_heights_prop_of_prime_spectrum_lem_2 (σ : MatrixLinearStateNs K) (hσ : σ.CoreArithmeticModelNs P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : MatrixLinearStateNs K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    MatrixLinearStateNs.CoreArithmeticNs24 P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨abelian_heights_prop_of_prime_spectrum_lem_28 P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem abelian_heights_prop_of_prime_spectrum_lem_40 (σ : MatrixLinearStateNs K) (hσ : σ.CoreArithmeticModelNs P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (coeff_ne_zero_of_val_lem : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    MatrixLinearStateNs.CoreArithmeticNs24 P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨abelian_heights_prop_of_prime_spectrum_lem_28 P A C σ hσ hA coeff_ne_zero_of_val_lem hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (abelian_heights_prop_of_prime_spectrum_lem_28 P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end Corollaries.SumProduct.AbelianHeightsNs440
