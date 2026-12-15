module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1586
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.MatrixLinear.CoreArithmeticNs3528MatrixLinearLe
public import Proofs.ArtinGalois.AnalyticZeroFreeIdealNormIdealPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisGaloisPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
open AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ideal_norm_ideal_sum_le_lem (w : CombinatoricsGraphNs232 L) (p₀ : CoreArithmeticNs226 L) (hs : (p₀.1.P : ℕ) ∈ AnalyticZeroFree.primeAbsDef_8 L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.artinGaloisDef_1328 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (artinGaloisDef_1586 R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact prime_mem_lem_20 _
  have val_fld_1804 : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (prime_eq_lem_114 p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (ideal_norm_ideal_discr_dvd_lem hs (val_fld_1804 σ)).1
  obtain ⟨a, ha, matrix_linear_eq_lem_2406, hao, h_mem_hyp_2864⟩ :=
    AnalyticZeroFree.Field.CoreArithmeticNs3528.ideal_prime_ne_lem_12 (w.val_fld_6436.artin_galois_prop_of_galois_lem_18 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, h_tendsto_hyp_68⟩ :=
    AnalyticZeroFree.Field.CoreArithmeticNs3528.ideal_prime_ne_lem_12 (w.val_fld_6436.artin_galois_prop_of_galois_lem_18 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [h_mem_hyp_2864, h_tendsto_hyp_68]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : artinGaloisDef_1586 R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold artinGaloisDef_1586
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : artinGaloisDef_1586 R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold artinGaloisDef_1586
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact AnalyticZeroFree.Field.CoreArithmeticNs3528.matrix_linear_prop_of_ideal_norm_ideal_lem_2 p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, matrix_linear_eq_lem_2406⟩
      (fun k schemes_curves_mem_lem_272 _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k schemes_curves_mem_lem_272 _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs326
