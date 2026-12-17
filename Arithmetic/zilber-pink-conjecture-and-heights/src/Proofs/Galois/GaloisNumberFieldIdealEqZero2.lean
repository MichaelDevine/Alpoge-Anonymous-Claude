module
public import Proofs.Galois.GaloisNumberFieldAlgHom34
public import Proofs.Measure.MeasureGaloisNumberFieldDefs13
public import Proofs.NumberField.NumberFieldSubmoduleIdealLe2
public import Proofs.Galois.GaloisNumberFieldPlaceEq26
public import Proofs.Galois.GaloisNumberFieldAlgHom39

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs617
open aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem number_field_ideal_eq_zero_of_alg_hom_lem (w : AuxNs1686 L) (p₀ : aux_sym_360 L) (hs : (p₀.1.P : ℕ) ∈ aux_sym_9833.primeDef_167 L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (algHomDef_267 R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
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
    exact ring_hom_mem_lem_6 _
  have aux_sym_3171 : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (of_prime_lem_68 p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (ideal_eq_lem_17 hs (aux_sym_3171 σ)).1
  obtain ⟨a, ha, aux_sym_2090, hao, h_step_37184⟩ :=
    aux_sym_9833.Field.AuxNs6046.number_field_ideal_le_lem (w.fld_2853.of_galois_number_field_lem_11 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, h_step_29025⟩ :=
    aux_sym_9833.Field.AuxNs6046.number_field_ideal_le_lem (w.fld_2853.of_galois_number_field_lem_11 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [h_step_37184, h_step_29025]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : algHomDef_267 R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold algHomDef_267
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : algHomDef_267 R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold algHomDef_267
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact aux_sym_9833.Field.AuxNs6046.ideal_finset_le_lem_5 p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, aux_sym_2090⟩
      (fun k aux_sym_6640 _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k aux_sym_6640 _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end aux_sym_9833.Field.AuxNs305.AuxNs617
