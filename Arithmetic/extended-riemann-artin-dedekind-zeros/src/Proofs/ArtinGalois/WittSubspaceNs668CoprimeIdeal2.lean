import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.WittSubspaceNs668ArtinGaloisEq
import Proofs.ArtinGalois.WittSubspaceNs668ArtinGaloisEqPart2
import Proofs.ZetaLSeries.WittSubspaceNs668IdealNormIdeal

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma coprime_prop_of_ideal_lem_2 (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra coeff_ne_zero_of_val_lem
  exact hm (le_sup_right.trans_eq (hp.eq_of_le coeff_ne_zero_of_val_lem le_sup_left).symm)

private lemma artin_galois_ne_zero_of_ideal_lem_2 (c e f : ZetaLSeriesNs6 K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.IdealSuppSchemeStruct) (p : Ideal (𝓞 K))
    (matrix_linear_eq_lem_7668 : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField matrix_linear_eq_lem_7668 (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (coprime_prop_of_ideal_lem_2 p c.modulus matrix_linear_eq_lem_7668 h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (coprime_prop_of_ideal_lem_2 p f.modulus matrix_linear_eq_lem_7668 h2)
  have coeff_ne_zero_of_val_lem : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact coeff_ne_zero_of_val_lem ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem card_eq_of_ideal_lem_2 (hr : InfPlaceGaloisIdealStruct) (hhk : DiffNormStruct)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : ZetaLSeriesNs6 K) (c' : ZetaLSeriesNs6 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → ZetaLSeriesNs6 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun I) :
    ((ArtinGaloisNs2122.card_sum_dvd_lem K K').filter fun χ ↦ (d χ).IdealSuppSchemeStruct).card = if c'.IdealSuppSchemeStruct then 1 else 0 := by
  have key : ∀ χ, (d χ).IdealSuppSchemeStruct → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).modulus, ?_, fun p hp hle ↦
      artin_galois_ne_zero_of_ideal_lem_2 c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.val_fld_6644, (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).val_fld_6644⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := zeta_lseries_prop_of_ideal_lem_4 hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine artin_galois_eq_of_ideal_lem_10 hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [ArtinGaloisNs2122.card_sum_dvd_lem], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (artin_galois_prop_of_ideal_lem_10 hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end Deduction.WittSubspaceNs668
