module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsLawsNs6.AbelianHeightsLawsNs8
open Finset Real NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section Laws
variable {Ω Ω₁ Ω₂ α β : Type}

private lemma log_sum_mem_lem_38 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) :
    μ.artinGaloisDef_934 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.normDef_24 fun ω' => X ω' = X ω) := by
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [← sum_fiberwise_of_maps_to (g := X) (t := μ.supp.image X) fun ω hω => mem_image_of_mem X hω]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ω ∈ μ.supp.filter (fun ω => X ω = x),
      μ.w ω * -Real.log (μ.normDef_24 fun ω' => X ω' = X ω) = μ.w ω * -Real.log (μ.normDef_24 fun ω' => X ω' = x) := by
    intro ω hω
    rw [(mem_filter.1 hω).2]
  rw [sum_congr rfl h, ← sum_mul]
  simp only [Real.negMulLog, CoreArithmeticNs1810.normDef_24]
  ring

private lemma abelian_heights_eq_lem_2800 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.artinGaloisDef_934 X = μ.artinGaloisDef_934 Y := by
  rw [log_sum_mem_lem_38, log_sum_mem_lem_38]
  refine sum_congr rfl fun ω _ => ?_
  have hp : (μ.normDef_24 fun ω' => X ω' = X ω) = μ.normDef_24 fun ω' => Y ω' = Y ω := by
    unfold CoreArithmeticNs1810.normDef_24
    exact sum_congr (filter_congr fun ω' _ => h ω ω') fun _ _ => rfl
  rw [hp]

private lemma core_arithmetic_eq_lem_6750 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (E : Ω₁ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.1) = μ₁.normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem
  rw [sum_filter, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  by_cases hE : E a <;> simp [hE, ← mul_sum, h₂.2]

private lemma core_arithmetic_eq_lem_1618 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (E : Ω₂ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.2) = μ₂.normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem
  rw [sum_filter, sum_filter, sum_product_right]
  refine sum_congr rfl fun b _ => ?_
  by_cases hE : E b <;> simp [hE, ← sum_mul, h₁.2]

private lemma abelian_heights_ne_zero_lem_188 {s : Finset Ω} (hs : s.Nonempty) : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := by
  have hc : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp [CoreArithmeticNs1810.ncard_eq_lem], ?_⟩
  simp only [CoreArithmeticNs1810.ncard_eq_lem, sum_const, nsmul_eq_mul]
  field_simp

end Laws

private lemma polynomial_rings_iff_lem_36 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K) :
    combinatoricsGraphDef_30 P n x = combinatoricsGraphDef_30 P n y ↔ ∀ q ∈ P, x - y ∈ AbelianHeightsNs542.abelianHeightsDef_676 q (n q) := by
  constructor
  · intro h q hq
    exact (AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q n x y hq).1 (congrFun h q)
  · intro h
    funext q
    by_cases hq : q ∈ P
    · exact (AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q n x y hq).2 (h q hq)
    · simp [combinatoricsGraphDef_30, hq]

private lemma abelian_heights_iff_of_prime_spectrum_lem_12 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (x y : K) :
    combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) x = combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) y ↔
      combinatoricsGraphDef_30 P n x = combinatoricsGraphDef_30 P n y ∧ x - y ∈ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) := by
  simp only [polynomial_rings_iff_lem_36]
  constructor
  · intro h
    refine ⟨fun q' hq' => ?_, by simpa using h q hq⟩
    have h1 := h q' hq'
    by_cases h_step_hyp_62604 : q' = q
    · rw [h_step_hyp_62604] at h1 ⊢
      simp only [Function.update_self] at h1
      exact AbelianHeightsNs542.abs_ne_zero_lem_180 q (by omega : n q ≤ n q + 1) h1
    · simpa [Function.update_of_ne h_step_hyp_62604] using h1
  · rintro ⟨h, h'⟩ q' hq'
    by_cases h_step_hyp_62604 : q' = q
    · rw [h_step_hyp_62604]
      simpa using h'
    · simpa [Function.update_of_ne h_step_hyp_62604] using h q' hq'

omit [NumberField K] in
private lemma prime_spectrum_iff_lem (S : AddSubgroup K) (a a' : K) : (a : K ⧸ S) = a' ↔ a - a' ∈ S := by
  rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, ← sub_eq_add_neg]

private lemma abelian_heights_eq_of_prime_spectrum_lem_38 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) {γ : Type}
    (S : Ω → γ) :
    μ.abelianHeightsDef_846 Z (fun ω => (S ω, combinatoricsGraphDef_30 P n (Z ω))) -
        μ.abelianHeightsDef_846 Z (fun ω => (S ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.abelianHeightsDef_846 (fun ω => (Z ω : K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1))) (fun ω => (S ω, combinatoricsGraphDef_30 P n (Z ω))) := by
  have e1 : μ.artinGaloisDef_934 (fun ω => (Z ω, (S ω, combinatoricsGraphDef_30 P n (Z ω)))) =
      μ.artinGaloisDef_934 (fun ω => (Z ω, (S ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω)))) := by
    refine abelian_heights_eq_lem_2800 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨h1, h2, by rw [h1]⟩
  have e2 : μ.artinGaloisDef_934 (fun ω => (S ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω))) =
      μ.artinGaloisDef_934 (fun ω => ((Z ω : K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1)), (S ω, combinatoricsGraphDef_30 P n (Z ω)))) := by
    refine abelian_heights_eq_lem_2800 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, abelian_heights_iff_of_prime_spectrum_lem_12 n hq, prime_spectrum_iff_lem]
    tauto
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [e1, e2]
  ring

private lemma abelian_heights_eq_of_prime_spectrum_lem_8 {Ω : Type} (μ : CoreArithmeticNs1810 Ω) {P : Finset (HeightOneSpectrum (𝓞 K))}
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (Z : Ω → K) :
    μ.abelianHeightsDef_846 Z (fun ω => combinatoricsGraphDef_30 P n (Z ω)) -
        μ.abelianHeightsDef_846 Z (fun ω => combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.abelianHeightsDef_846 (fun ω => (Z ω : K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1))) (fun ω => combinatoricsGraphDef_30 P n (Z ω)) := by
  have e1 : μ.artinGaloisDef_934 (fun ω => (Z ω, combinatoricsGraphDef_30 P n (Z ω))) =
      μ.artinGaloisDef_934 (fun ω => (Z ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω))) := by
    refine abelian_heights_eq_lem_2800 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
    · rintro ⟨h1, -⟩
      exact ⟨h1, by rw [h1]⟩
  have e2 : μ.artinGaloisDef_934 (fun ω => combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (Z ω)) =
      μ.artinGaloisDef_934 (fun ω => ((Z ω : K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1)), combinatoricsGraphDef_30 P n (Z ω))) := by
    refine abelian_heights_eq_lem_2800 μ _ _ fun ω ω' => ?_
    simp only [Prod.mk.injEq, abelian_heights_iff_of_prime_spectrum_lem_12 n hq, prime_spectrum_iff_lem]
    tauto
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [e1, e2]
  ring

private lemma abelian_heights_eq_lem_2294 (σ : MatrixLinearStateNs K) (B C : Finset K) :
    σ.schemes_curves_eq_lem_2 B C = (CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C)) := by
  simp only [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem]
  congr 1
  funext p
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem abelian_heights_lt_of_prime_spectrum_lem_2 {ε κ : ℝ} (hA : IsAbelianHeightsNePred8 ε κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty) (hC : C.Nonempty)
    (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) :
    κ < ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).normDef_24
      fun p => p.1.1 - p.2.1 ∉ AbelianHeightsNs542.abelianHeightsDef_676 q (σ.n q + 1) := by
  by_contra hlt
  have hle := not_lt.1 hlt
  have hV := hst.1
  have coeff_ne_zero_of_val_lem : σ.A'.Nonempty := hV.2.1
  set S := AbelianHeightsNs542.abelianHeightsDef_676 q (σ.n q + 1) with hS
  set n' := Function.update σ.n q (σ.n q + 1) with hn'
  have hP₁ : (CoreArithmeticNs1810.ncard_eq_lem σ.A').IsSumLePred20 := abelian_heights_ne_zero_lem_188 coeff_ne_zero_of_val_lem
  have hP₂ : (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C)).IsSumLePred20 := abelian_heights_ne_zero_lem_188 (hB.product hC)
  have h_step_hyp_28838 := abelian_heights_eq_lem_2294 σ B C
  have diff_det_eq_of_matrix_lem_6 : ((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C))).IsPrimeSpectrumMemPred2
      (fun ω : K × K × K => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1))
      (fun ω => (combinatoricsGraphDef_30 P σ.n ω.1, combinatoricsGraphDef_30 P σ.n ω.2.1, (ω.1 : K ⧸ S) + (ω.2.1 : K ⧸ S))) := by
    intro ω _ ω' _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨hs, hr⟩ := h
    refine ⟨hr, ?_, by rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hs]⟩
    rw [polynomial_rings_iff_lem_36] at hr ⊢
    intro q' hq'
    have hb : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination hs
    rw [hb]
    exact neg_mem (hr q' hq')
  have h_step_hyp_19802 : (((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C))).IsSumEqPred
      (fun ω : K × K × K => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1))).normDef_24
        (fun p => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) ≤ κ := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun p : (K × K × K) × (K × K × K) => (p.1.1 : K ⧸ S) ≠ (p.2.1 : K ⧸ S)) =
        fun p => p.1.1 - p.2.1 ∉ S := by
      funext p
      simp only [ne_eq, prime_spectrum_iff_lem]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← h_step_hyp_28838]
    exact hle
  have h_step_hyp_36432 := hA (CoreArithmeticNs1810.ncard_eq_lem σ.A') (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C)) (fun a => (a : K ⧸ S)) (fun a => combinatoricsGraphDef_30 P σ.n a)
    (fun p : K × K => (p.1 : K ⧸ S)) (fun p => combinatoricsGraphDef_30 P σ.n p.1)
    (fun ω : K × K × K => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) hP₁ hP₂ diff_det_eq_of_matrix_lem_6 h_step_hyp_19802
  have t1 : (CoreArithmeticNs1810.ncard_eq_lem σ.A').abelianHeightsDef_846 (fun a => (a : K ⧸ S)) (fun a => combinatoricsGraphDef_30 P σ.n a) =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => (ω.1 : K ⧸ S)) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) := by
    rw [h_step_hyp_28838]
    exact (CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _
      fun E => core_arithmetic_eq_lem_6750 _ _ hP₂ fun a : K => E ((a : K ⧸ S), combinatoricsGraphDef_30 P σ.n a)).symm
  have t2 : (CoreArithmeticNs1810.ncard_eq_lem (B ×ˢ C)).abelianHeightsDef_846 (fun p : K × K => (p.1 : K ⧸ S)) (fun p => combinatoricsGraphDef_30 P σ.n p.1) =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => (ω.2.1 : K ⧸ S)) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) := by
    rw [h_step_hyp_28838]
    exact (CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _
      fun E => core_arithmetic_eq_lem_1618 _ _ hP₁ fun p : K × K => E ((p.1 : K ⧸ S), combinatoricsGraphDef_30 P σ.n p.1)).symm
  rw [t1, t2, ← h_step_hyp_28838] at h_step_hyp_36432
  refine hst.2.2.2 ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ ⟨⟨?_, Or.inl rfl, ?_, ?_, ?_⟩, ?_,
    Or.inr ⟨rfl, rfl, rfl, rfl, rfl, q, hq, rfl⟩⟩
  · exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      fun a ha a' ha' c hc h => hV.2.2.2.2 a ha a' ha' c hc ((abelian_heights_iff_of_prime_spectrum_lem_12 σ.n hq a a').1 h).1⟩
  · exact disjoint_empty_right _
  · exact union_empty _
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, le_rfl, le_rfl⟩
      show σ.n q' ≤ Function.update σ.n q (σ.n q + 1) q'
      rw [Function.update_apply]
      split_ifs with h
      · rw [h]; omega
      · exact le_rfl
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · have hc : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos.ne'
    have h_eq_hyp_8354 : ∀ f : MatrixLinearStateNs K → ℝ, MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩ f =
        f ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ := by
      intro f
      simp [MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem, hc]
    rw [h_eq_hyp_8354, h_eq_hyp_8354]
    have e1 := abelian_heights_eq_of_prime_spectrum_lem_38 (σ.schemes_curves_eq_lem_2 B C) σ.n hq (fun ω : K × K × K => ω.1) (fun ω => ω.1 + ω.2.1)
    have e2 := abelian_heights_eq_of_prime_spectrum_lem_8 (σ.schemes_curves_eq_lem_2 B C) σ.n hq (fun ω : K × K × K => ω.1)
    have matrix_linear_eq_lem_9940 := abelian_heights_eq_of_prime_spectrum_lem_8 (σ.schemes_curves_eq_lem_2 B C) σ.n hq (fun ω : K × K × K => ω.2.1)
    have hl : MatrixLinearStateNs.schemes_curves_eq_lem_2 B C ⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ = σ.schemes_curves_eq_lem_2 B C := rfl
    rw [← hn', ← hS] at e1 e2 matrix_linear_eq_lem_9940
    have h_finrank_eq_hyp_16 := congrArg (fun t => ε * t) e2
    have h_sum_hyp_146 := congrArg (fun t => ε * t) matrix_linear_eq_lem_9940
    simp only [MatrixLinearStateNs.IsLogPrimeEqPred, MatrixLinearStateNs.tensorLiouvilleDef_76, hl]
    linarith

end Corollaries.SumProduct.AbelianHeightsLawsNs6.AbelianHeightsLawsNs8
