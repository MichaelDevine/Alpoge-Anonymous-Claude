module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain MvPolynomial Arithmetic2.V.EffectiveForm

private lemma val_eq_of_prime_spectrum_lem_26 {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) (h : nat_deg_exists_lem p x = 0) : p.valuation K x = 1 := by
  have h0 : p.valuation K x ≠ 0 := by simpa using hx
  have hl : WithZero.log (p.valuation K x) = 0 := by
    unfold nat_deg_exists_lem at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem mvpoly_poly_eq_lem_1682 : IsAbelianHeightsEqPred234 := by
  intro hB G hF g k hg K _ _ hK s t hs ht hex Q hQ
  have hf : Bounded2 g (X 1 - 1 : MvPolynomial (Fin 2) ℤ) := by
    have h1 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.1 1
    have h2 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.2.1 (-1) (by norm_num)
    have h3 := (hB (Fin 2) (Fin 2) 1 g (X 1) (C (-1))).2.2.2.2.2.1 h1 h2
    have h4 := (hB (Fin 2) (Fin 2) 2 g (X 1 + C (-1)) 0).1 (by omega) h3
    simpa [sub_eq_add_neg] using h4
  rcases hF g k (X 1 - 1) hg hf K hK s 1 t (by simp) (by simp) hs one_ne_zero
    (fun j => ⟨(ht j).1, (ht j).2, by simpa using (ht j).2⟩) with h | h
  · exact absurd h hex
  have hQ' : ∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1 := fun p hp =>
    ⟨val_eq_of_prime_spectrum_lem_26 p hs (hQ p hp).1,
      fun j => val_eq_of_prime_spectrum_lem_26 p (ht j).1 ((hQ p hp).2 j)⟩
  have hE := h Q hQ'
  have hc : ∀ (p : HeightOneSpectrum (𝓞 K)) j,
      Corollaries.WittSubspaceNs746.convex_measure_eq_lem_1400 (p.valuation K) (t j) (1 * t j) = max 0 (nat_deg_exists_lem p (t j - 1)) := by
    intro p j
    simp [Corollaries.WittSubspaceNs746.convex_measure_eq_lem_1400, max_self]
    rfl
  simp only [hc] at hE
  have hH : Corollaries.WittSubspaceNs746.abelian_heights_le_lem_32 s 1 t =
      Height.logHeight₁ s + ∑ j, (Height.logHeight₁ (t j) + 2 * Height.logHeight₁ (t j - 1)) := by
    simp only [Corollaries.WittSubspaceNs746.abelian_heights_le_lem_32, Height.logHeight₁_one, one_mul, add_zero]
    congr 1; refine sum_congr rfl fun j _ => by ring
  rw [hH] at hE
  have core_arithmetic_exists_lem_630 : ∀ p ∈ Q, ∑ j, (max 0 (nat_deg_exists_lem p (t j - 1)) : ℝ) * logNorm p ≤
      ((∑ j, max 0 (nat_deg_exists_lem p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (nat_deg_exists_lem p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries.WittSubspaceNs746.logNorm p + logNorm p := by
    intro p _
    have hn : (0 : ℝ) ≤ logNorm p := Real.log_natCast_nonneg _
    have hi : ((if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (nat_deg_exists_lem p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
    have : Corollaries.WittSubspaceNs746.logNorm p = logNorm p := rfl
    rw [this, ← sum_mul]; push_cast at hi ⊢; nlinarith
  calc ∑ p ∈ Q, ∑ j, (max 0 (nat_deg_exists_lem p (t j - 1)) : ℝ) * logNorm p
      ≤ ∑ p ∈ Q, (((∑ j, max 0 (nat_deg_exists_lem p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (nat_deg_exists_lem p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * Corollaries.WittSubspaceNs746.logNorm p + logNorm p) :=
        sum_le_sum core_arithmetic_exists_lem_630
    _ ≤ _ := by rw [sum_add_distrib]; linarith

end Corollaries.SumProduct
