module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma abelian_heights_le_of_prime_spectrum_lem_2 {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ nat_deg_exists_lem q (x - y)) (h₂ : n ≤ nat_deg_exists_lem q (y - z)) : n ≤ nat_deg_exists_lem q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have h_ne_zero_hyp_486 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have core_arithmetic_eq_lem_15176 : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold nat_deg_exists_lem at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (core_arithmetic_eq_lem_15176 _ h_ne_zero_hyp_486) (core_arithmetic_eq_lem_15176 _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (core_arithmetic_eq_lem_15176 _ h_ne_zero_hyp_486) (core_arithmetic_eq_lem_15176 _ hyz)).2 h
    omega

private lemma abelian_heights_subset_of_prime_spectrum_lem {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ nat_deg_exists_lem q (x - x') ∧ n q ≤ nat_deg_exists_lem q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    combinatoricsGraphDef_30 P n x q ⊆ combinatoricsGraphDef_30 P n x' q := by
  unfold combinatoricsGraphDef_30
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (abelian_heights_le_of_prime_spectrum_lem_2 hyx hy (h q).1)
  · exact subset_rfl

private lemma abelian_heights_eq_of_prime_spectrum_lem_14 {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ nat_deg_exists_lem q (x - x') ∧ n q ≤ nat_deg_exists_lem q (x' - x)) : combinatoricsGraphDef_30 P n x = combinatoricsGraphDef_30 P n x' :=
  funext fun q => (abelian_heights_subset_of_prime_spectrum_lem h q).antisymm (abelian_heights_subset_of_prime_spectrum_lem (fun q => (h q).symm) q)

private lemma abs_sum_mem_of_prime_spectrum_lem (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    combinatoricsGraphDef_30 P (fun q => -∑ p ∈ A ×ˢ A, |nat_deg_exists_lem q (p.1 - p.2)|) a =
      combinatoricsGraphDef_30 P (fun q => -∑ p ∈ A ×ˢ A, |nat_deg_exists_lem q (p.1 - p.2)|) a' := by
  refine abelian_heights_eq_of_prime_spectrum_lem_14 fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |nat_deg_exists_lem q (p.1 - p.2)| ≤ nat_deg_exists_lem q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |nat_deg_exists_lem q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma abelian_heights_prop_of_prime_spectrum_lem_22 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_step_hyp_54620 : Setoid K) : (MatrixLinearStateNs.polynomial_rings_exists_lem_6 A n₀ h_step_hyp_54620).CoreArithmeticModelNs P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => h_step_hyp_54620.iseqv.refl c⟩

theorem abelian_heights_eq_lem_794 : IsPrimeSpectrumLogEqZeroPred := by
  intro h_step_hyp_48952 h_step_hyp_19062 h_eq_hyp_3940 η κ R₀ K _ _ P A B C N h_step_hyp_54620 hη h_le_hyp_6070 hκ h_step_hyp_44066 hR₀ hA hB hC h_ne_zero_hyp_1368 val_fld_5594 hAN hBN h_det_le_hyp hP _
    h_step_hyp_37910 h_log_le_hyp_632 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, h_step_hyp_22378⟩ := h_step_hyp_19062 h_step_hyp_48952 (η / 70) κ R₀ K P A B C
    (MatrixLinearStateNs.polynomial_rings_exists_lem_6 A (fun q => -∑ p ∈ A ×ˢ A, |nat_deg_exists_lem q (p.1 - p.2)|) h_step_hyp_54620) (by positivity) hκ h_step_hyp_44066 hB hC hP
    (abelian_heights_prop_of_prime_spectrum_lem_22 P A C hA _ h_step_hyp_54620)
  by_contra hno
  push Not at hno
  exact h_eq_hyp_3940 h_step_hyp_48952 η κ R₀ K P A B C N _ h_step_hyp_54620 L hη h_le_hyp_6070 hκ h_step_hyp_44066 hR₀ hA hB hC h_ne_zero_hyp_1368 val_fld_5594 hAN hBN h_det_le_hyp h_step_hyp_37910 h_log_le_hyp_632
    hstart hAB hAC (fun a ha a' ha' => abs_sum_mem_of_prime_spectrum_lem P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover h_step_hyp_22378

end Corollaries.SumProduct
