module
public import Proofs.AbelianHeights.CorollariesIdealNormIdeal
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem val_eq_of_prime_spectrum_lem_32 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ valPrimeSpectrumDef_6 v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem prime_spectrum_abs_ne_zero_lem (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨a, ha, ho⟩ := val_eq_of_prime_spectrum_lem_32 v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at core_arithmetic_eq_lem_15176
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem val_iff_lem_412 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ valPrimeSpectrumDef_6 v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  obtain ⟨a, ha, ho⟩ := val_eq_of_prime_spectrum_lem_32 v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem abelian_heights_le_of_prime_spectrum_lem_14 (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < valPrimeSpectrumDef_6 v (j - 1728)) : 0 ≤ valPrimeSpectrumDef_6 v j := by
  rw [val_iff_lem_412]
  have h1 := (val_iff_lem_412 v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem abelian_heights_eq_zero_of_prime_spectrum_ideal_lem (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : valPrimeSpectrumDef_6 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [valPrimeSpectrumDef_6, h1]

private theorem abelian_heights_ne_zero_of_prime_spectrum_lem_4 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : IsPrimeSpectrumLtPred v j) : valPrimeSpectrumDef_6 v j ≠ 0 ∨ valPrimeSpectrumDef_6 v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem sum_le_lem_544 {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem prime_spectrum_abs_le_lem (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    idealNormIdealDiscrDef (primeSpectrumDef_66 (6 * p) j₁) + idealNormIdealDiscrDef (primeSpectrumDef_38 (6 * p) M j₁) ≤
      IsPrimeSpectrumIdealNormIdealEqZeroPred M p j₁ j₂ +
        idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := primeSpectrumDef_66 (6 * p) j₁
  set B := primeSpectrumDef_38 (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧
    -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₂ ∧ (IsPrimeSpectrumLtPred v j₁ ∨ IsPrimeSpectrumLtPred v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | valPrimeSpectrumDef_6 v j₂ ≤ -(M : ℤ)} with h_step_hyp_51040
  have hS₂ : S₂.Finite := (prime_spectrum_abs_ne_zero_lem j₂).subset fun v core_arithmetic_eq_lem_15176 => by
    simp only [h_step_hyp_51040, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((prime_spectrum_abs_ne_zero_lem j₁).union (prime_spectrum_abs_ne_zero_lem (j₁ - 1728))).union
      ((prime_spectrum_abs_ne_zero_lem j₂).union (prime_spectrum_abs_ne_zero_lem (j₂ - 1728)))).subset fun v core_arithmetic_eq_lem_15176 => ?_
    rcases core_arithmetic_eq_lem_15176.2.2.2 with h | h
    · exact Or.inl (abelian_heights_ne_zero_of_prime_spectrum_lem_4 h)
    · exact Or.inr (abelian_heights_ne_zero_of_prime_spectrum_lem_4 h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      valPrimeSpectrumDef_6 v (6 * p : F) = 0 := fun v h => by
    have h1 := abelian_heights_eq_zero_of_prime_spectrum_ideal_lem v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ → IsPrimeSpectrumLtPred v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt mvpoly_poly_submodule_exists_lem_6 => by
    by_cases h₂ : -(M : ℤ) < valPrimeSpectrumDef_6 v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl mvpoly_poly_submodule_exists_lem_6⟩
    · exact Or.inr (show valPrimeSpectrumDef_6 v j₂ ≤ -(M : ℤ) by omega)
  have h_le_hyp_432 : ∀ v ∈ A, 0 ≤ valPrimeSpectrumDef_6 v j₁ := fun v core_arithmetic_eq_lem_15176 => by
    rcases core_arithmetic_eq_lem_15176.2 with h | h | h
    · omega
    · omega
    · exact abelian_heights_le_of_prime_spectrum_lem_14 v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176)
    · refine hsplit v core_arithmetic_eq_lem_15176.1 (by have := h_le_hyp_432 v core_arithmetic_eq_lem_15176; omega) ?_
      rcases core_arithmetic_eq_lem_15176.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := core_arithmetic_eq_lem_15176
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v h_det_lt_hyp_2 h_step_hyp_54058
    have := h_le_hyp_432 v h_det_lt_hyp_2
    have := h_step_hyp_54058.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold idealNormIdealDiscrDef IsPrimeSpectrumIdealNormIdealEqZeroPred
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (sum_le_lem_544 g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem abelian_heights_eq_lem_696 (M p : ℕ) (j₁ j₂ : F) :
    IsPrimeSpectrumIdealNormIdealEqZeroPred M p j₁ j₂ = IsPrimeSpectrumIdealNormIdealEqZeroPred M p j₂ j₁ := by
  unfold IsPrimeSpectrumIdealNormIdealEqZeroPred
  congr 1
  refine finsum_congr fun v => ?_
  have h : (valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₂ ∧
      (IsPrimeSpectrumLtPred v j₁ ∨ IsPrimeSpectrumLtPred v j₂)) ↔ (valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧
      -(M : ℤ) < valPrimeSpectrumDef_6 v j₂ ∧ -(M : ℤ) < valPrimeSpectrumDef_6 v j₁ ∧ (IsPrimeSpectrumLtPred v j₂ ∨ IsPrimeSpectrumLtPred v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end Corollaries
