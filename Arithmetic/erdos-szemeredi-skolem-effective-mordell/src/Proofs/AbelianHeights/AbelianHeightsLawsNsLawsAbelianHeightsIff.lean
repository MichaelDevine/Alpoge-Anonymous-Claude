module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum
public import Proofs.CoreArithmetic.CoreArithmeticNs1750CoreArithmeticMem
public import Proofs.AbelianHeights.AbelianHeightsNs440AbelianHeightsEq
public import Proofs.AbelianHeights.AbelianHeightsNs442AbelianHeightsEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3966CoreArithmeticEq
public import Proofs.AbelianHeights.AbelianHeightsNs406AbelianHeightsIff

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsLawsNs
open Finset Real NumberField IsDedekindDomain AbelianHeightsNs542 AbelianHeightsNs448
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma abelian_heights_iff_of_prime_spectrum_lem_4 {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {g : ℤ} (hg : 0 ≤ g) (a a' : K) :
    combinatoricsGraphDef_30 P (Function.update n q (n q + g)) a = combinatoricsGraphDef_30 P (Function.update n q (n q + g)) a' ↔
      combinatoricsGraphDef_30 P n a = combinatoricsGraphDef_30 P n a' ∧ a - a' ∈ abelianHeightsDef_676 q (n q + g) := by
  have hle : n ≤ Function.update n q (n q + g) := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hg]
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨AbelianHeightsNs440.abelian_heights_eq_of_prime_spectrum_lem_26 P hle h, ?_⟩
    have h' := congrFun h q
    rw [abelian_heights_iff_of_prime_spectrum_lem_16 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, h'⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [abelian_heights_iff_of_prime_spectrum_lem_16 q' _ a a' hq']
      by_cases h_step_hyp_62604 : q' = q
      · subst h_step_hyp_62604; simpa using h'
      · have := congrFun h q'
        rw [abelian_heights_iff_of_prime_spectrum_lem_16 q' _ a a' hq'] at this
        simpa [Function.update_of_ne h_step_hyp_62604] using this
    · simp [combinatoricsGraphDef_30, hq']

private lemma abelian_heights_iff_of_prime_spectrum_lem_14 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    absPrimeSpectrumDef q k x = absPrimeSpectrumDef q k y ↔ x - y ∈ abelianHeightsDef_676 q k := by
  constructor
  · intro h
    have hx : x ∈ absPrimeSpectrumDef q k x := by simp [absPrimeSpectrumDef]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [absPrimeSpectrumDef, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (abelianHeightsDef_676 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (abelianHeightsDef_676 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

section Laws
variable {Ω α β : Type}

private lemma log_le_lem_828 (hL : IsLogEqZeroPred) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → Bool) :
    0 ≤ μ.abelianHeightsDef_846 X Y - μ.abelianHeightsDef_846 X (fun ω => (Y ω, Z ω)) ∧
      μ.abelianHeightsDef_846 X Y - μ.abelianHeightsDef_846 X (fun ω => (Y ω, Z ω)) ≤ Real.log 2 := by
  have diff_det_eq_of_matrix_lem_6 : μ.IsPrimeSpectrumMemPred2 (fun ω => (Y ω, Z ω)) Y := fun _ _ _ _ h => (Prod.ext_iff.1 h).1
  have h0 := (hL μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 diff_det_eq_of_matrix_lem_6
  refine ⟨by linarith, ?_⟩
  have c1 := (hL μ Z Y X hμ).2.2.2.2.2
  have c2 := (hL μ X Y Z hμ).2.2.2.2.2
  have h_step_hyp_14074 := CoreArithmeticNs3966.abelian_heights_eq_lem_202 μ X Z Y
  have hn := (hL μ Z (fun ω => (Y ω, X ω)) X hμ).1
  have IsConvexMeasureExistsPred82 := (hL μ Z Y Y hμ).2.1
  have diff_on_diff_exists_lem_8 := (hL μ Z Y Y hμ).2.2.1
  have key : ∀ s : Finset Bool, Real.log (#s : ℝ) ≤ Real.log 2 := by
    intro s
    have hc : (#s : ℝ) ≤ 2 := by
      have : #s ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
      simp only [card_univ, Fintype.card_bool] at this
      exact_mod_cast this
    rcases (Nat.cast_nonneg (α := ℝ) #s).lt_or_eq with h | h
    · exact Real.log_le_log h hc
    · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  have h_log_eq_hyp_6 := diff_on_diff_exists_lem_8.trans (key _)
  have e : μ.abelianHeightsDef_846 X Y - μ.abelianHeightsDef_846 X (fun ω => (Y ω, Z ω)) =
      μ.abelianHeightsDef_846 Z Y - μ.abelianHeightsDef_846 Z (fun ω => (Y ω, X ω)) := by linarith
  rw [e]
  linarith

def IsAbelianHeightsIffPred (t : Finset Ω) (ω : Ω) : Bool := decide (ω ∈ t)

private lemma abelian_heights_eq_lem_2328 (s t u : Finset Ω) (primeSpectrumIdealPrimeDef : t ⊆ s) (hu : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t) (X : Ω → α)
    (Y : Ω → β) :
    (#t / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 X Y + (#u / #s : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem u).abelianHeightsDef_846 X Y =
      (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 X (fun ω => (Y ω, IsAbelianHeightsIffPred t ω)) := by
  have hu' : u = s \ t := by ext ω; simp [hu]
  subst hu'
  exact (CoreArithmeticNs1750.core_arithmetic_mem_lem_1056 s t primeSpectrumIdealPrimeDef X Y).symm

end Laws

omit [Field K] [NumberField K] in
private lemma abelian_heights_eq_of_sum_lem_16 {α β : Type} (A₁ B C : Finset K) (hA : A₁.Nonempty) (hC : C.Nonempty) (X : K → α)
    (Y : K → β) :
    (CoreArithmeticNs1810.ncard_eq_lem (A₁ ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => X ω.2.1) (fun ω => Y ω.2.1) =
      (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 X Y := by
  refine CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _ fun E => ?_
  rw [CoreArithmeticNs616.combinatorics_graph_eq_lem_4428, CoreArithmeticNs616.combinatorics_graph_eq_lem_4428]
  have hA' : (#A₁ : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have hcard : #((A₁ ×ˢ B ×ˢ C).filter fun ω => E (X ω.2.1, Y ω.2.1)) =
      #A₁ * (#(B.filter fun b => E (X b, Y b)) * #C) := by
    rw [show (A₁ ×ˢ B ×ˢ C).filter (fun ω => E (X ω.2.1, Y ω.2.1)) =
      A₁ ×ˢ ((B.filter fun b => E (X b, Y b)) ×ˢ C) by ext ω; simp only [mem_filter, mem_product]; tauto]
    simp [card_product]
  rw [hcard, card_product, card_product]
  push_cast
  field_simp


theorem abelian_heights_eq_of_prime_spectrum_lem_46 (hE : IsLogEqZeroPred) {ε κ κ₂ : ℝ} (hε : 0 < ε) (hκ₂ : 0 < κ₂) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K}
    (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K)
    (hx₀ : κ₂ * #σ.A' ≤ #(σ.A'.filter fun a => absPrimeSpectrumDef q (σ.n q + lift Δ) a = x₀ (combinatoricsGraphDef_30 P σ.n a))) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) ≤
      2 * Real.log 2 / (ε * κ₂) := by
  have core_arithmetic_eq_lem_15176 := hst.1
  have hA' : σ.A'.Nonempty := core_arithmetic_eq_lem_15176.2.1
  have hg : 0 ≤ lift Δ := by simp only [lift, matrix_det_eq_lem_112]; omega
  set g := lift Δ with h_step_hyp_50890
  set A₁ := σ.A'.filter fun a => absPrimeSpectrumDef q (σ.n q + g) a = x₀ (combinatoricsGraphDef_30 P σ.n a) with hA₁
  set n' := Function.update σ.n q (σ.n q + g) with hn'
  have hnn : σ.n ≤ n' := by
    intro q'
    by_cases h : q' = q
    · subst h; simp [hn', hg]
    · simp [hn', Function.update_of_ne h]
  have h_card_lt_hyp_8 : (0 : ℝ) < #σ.A' := by exact_mod_cast hA'.card_pos
  have h_ne_zero_hyp_1630 : A₁.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #A₁ := lt_of_lt_of_le (mul_pos hκ₂ h_card_lt_hyp_8) hx₀
    exact_mod_cast this
  have core_arithmetic_exists_lem_630 := AbelianHeightsNs440.abelian_heights_prop_of_prime_spectrum_lem_40 P A C σ core_arithmetic_eq_lem_15176 (filter_subset _ _) h_ne_zero_hyp_1630 hnn
  have hnc := hst.2.2.2 ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
  set s := σ.A' ×ˢ B ×ˢ C with hs
  set t := A₁ ×ˢ B ×ˢ C with ht
  have primeSpectrumIdealPrimeDef : t ⊆ s := product_subset_product (filter_subset _ _) subset_rfl
  set u := (σ.A' \ A₁) ×ˢ B ×ˢ C with hu
  have hu' : ∀ ω, ω ∈ u ↔ ω ∈ s ∧ ω ∉ t := by
    intro ω
    simp only [hs, ht, hu, mem_sdiff, mem_product]
    tauto
  have hB' : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  have hC' : (#C : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have h_step_hyp_55504 : (#σ.A' : ℝ) ≠ 0 := h_card_lt_hyp_8.ne'
  have h_eq_hyp_4336 : (#t / #s : ℝ) = #A₁ / #σ.A' := by
    rw [hs, ht, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have h_eq_hyp_8632 : (#u / #s : ℝ) = #(σ.A' \ A₁) / #σ.A' := by
    rw [hs, hu, card_product, card_product, card_product, card_product]
    push_cast
    field_simp
  have hμ : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := AbelianHeightsNs406.abelian_heights_ne_zero_lem_274 (hA'.product (hB.product hC))
  have hμt : (CoreArithmeticNs1810.ncard_eq_lem t).IsSumLePred20 := AbelianHeightsNs406.abelian_heights_ne_zero_lem_274 (h_ne_zero_hyp_1630.product (hB.product hC))
  have integral_eq_lem_234 : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β),
      (#A₁ / #σ.A' : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 X Y +
        (#(σ.A' \ A₁) / #σ.A' : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem ((σ.A' \ A₁) ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y =
      (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 X (fun ω => (Y ω, IsAbelianHeightsIffPred t ω)) := by
    intro α β X Y
    rw [← abelian_heights_eq_lem_2328 s t u primeSpectrumIdealPrimeDef hu' X Y, h_eq_hyp_4336, h_eq_hyp_8632]
  have hres : ∀ a ∈ A₁, ∀ a' ∈ A₁, combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' → combinatoricsGraphDef_30 P n' a = combinatoricsGraphDef_30 P n' a' := by
    intro a ha a' ha' h
    rw [hn', abelian_heights_iff_of_prime_spectrum_lem_4 σ.n hq hg]
    refine ⟨h, ?_⟩
    have h1 := (mem_filter.1 ha).2
    have h2 := (mem_filter.1 ha').2
    rw [← abelian_heights_iff_of_prime_spectrum_lem_14, h1, h2, h]
  have diff_det_eq_of_matrix_lem_6 : ∀ {γ : Type} (S : K × K × K → γ),
      (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (S ω, combinatoricsGraphDef_30 P n' ω.1)) =
        (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (S ω, combinatoricsGraphDef_30 P σ.n ω.1)) := by
    intro γ S
    refine CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_step_hyp_25444 h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, AbelianHeightsNs440.abelian_heights_eq_of_prime_spectrum_lem_26 P hnn h.2⟩
    · intro ω hω ω' h_step_hyp_25444 h
      simp only [Prod.mk.injEq] at h ⊢
      have h1 : ω.1 ∈ A₁ := (mem_product.1 hω).1
      have h2 : ω'.1 ∈ A₁ := (mem_product.1 h_step_hyp_25444).1
      exact ⟨h.1, hres _ h1 _ h2 h.2⟩
  have hdet' : (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P n' ω.1) =
      (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) := by
    refine CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hE hμt _ _ _ ?_ ?_
    · intro ω hω ω' h_step_hyp_25444 h
      exact AbelianHeightsNs440.abelian_heights_eq_of_prime_spectrum_lem_26 P hnn h
    · intro ω hω ω' h_step_hyp_25444 h
      exact hres _ (mem_product.1 hω).1 _ (mem_product.1 h_step_hyp_25444).1 h
  have h_tendsto_hyp_12 : σ.IsLogPrimeEqPred P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (MatrixLinearStateNs.IsLogPrimeEqPred P B C) =
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1)
          (fun ω => ((ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1), IsAbelianHeightsIffPred t ω))) +
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.2.2)
          (fun ω => ((ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2), IsAbelianHeightsIffPred t ω))) := by
    rw [← integral_eq_lem_234, ← integral_eq_lem_234]
    simp only [MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem, MatrixLinearStateNs.IsLogPrimeEqPred, MatrixLinearStateNs.schemes_curves_eq_lem_2]
    rw [diff_det_eq_of_matrix_lem_6 (fun ω => ω.1 + ω.2.1)]
    ring
  have hb1 := log_le_lem_828 hE _ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) (IsAbelianHeightsIffPred t)
  have hb2 := log_le_lem_828 hE _ hμ (fun ω => ω.2.2)
    (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (IsAbelianHeightsIffPred t)
  have h_eq_hyp_1620 := AbelianHeightsNs442.abelian_heights_le_lem_652 P A B C σ _ _ ε hε.le core_arithmetic_exists_lem_630 hnc (by rw [h_tendsto_hyp_12]; linarith)
  rw [h_tendsto_hyp_12] at h_eq_hyp_1620
  set t₁ : ℝ := #A₁ / #σ.A' with ht₁
  set t₂ : ℝ := #(σ.A' \ A₁) / #σ.A' with ht₂
  have h_eq_hyp_8346 : σ.tensorLiouvilleDef_76 P B C - MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ ⟨A₁, n', σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩
      (MatrixLinearStateNs.tensorLiouvilleDef_76 P B C) =
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (combinatoricsGraphDef_30 P σ.n ω.1, IsAbelianHeightsIffPred t ω))) +
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) -
        (t₁ * (CoreArithmeticNs1810.ncard_eq_lem t).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P n' ω.2.1) +
          t₂ * (CoreArithmeticNs1810.ncard_eq_lem u).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1))) +
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (Quotient.mk σ.lam ω.1, IsAbelianHeightsIffPred t ω))) +
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (Quotient.mk σ.mu ω.2.2, IsAbelianHeightsIffPred t ω))) +
      ((CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) -
        (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), IsAbelianHeightsIffPred t ω))) := by
    rw [← integral_eq_lem_234, ← integral_eq_lem_234, ← integral_eq_lem_234, ← integral_eq_lem_234]
    simp only [MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem, MatrixLinearStateNs.tensorLiouvilleDef_76, MatrixLinearStateNs.schemes_curves_eq_lem_2]
    rw [hdet']
    ring
  have hc1 := log_le_lem_828 hE _ hμ (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) (IsAbelianHeightsIffPred t)
  have hc3 := log_le_lem_828 hE _ hμ (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) (IsAbelianHeightsIffPred t)
  have h_eq_hyp_1426 := log_le_lem_828 hE _ hμ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (IsAbelianHeightsIffPred t)
  have h_eq_hyp_3754 := log_le_lem_828 hE _ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) (IsAbelianHeightsIffPred t)
  have complex_analytic_lt_lem_18 := abelian_heights_eq_of_sum_lem_16 σ.A' B C hA' hC (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b)
  have h_eq_hyp_9536 := abelian_heights_eq_of_sum_lem_16 A₁ B C h_ne_zero_hyp_1630 hC (fun b => b) (fun b => combinatoricsGraphDef_30 P n' b)
  have coreArithmeticDef_776 := abelian_heights_eq_of_sum_lem_16 σ.A' B C hA' hC (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => combinatoricsGraphDef_30 P σ.n b)
  have h_step_hyp_20486 : t₂ * (CoreArithmeticNs1810.ncard_eq_lem u).abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) =
      t₂ * (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b) := by
    rcases (σ.A' \ A₁).eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · simp [ht₂, he]
    · rw [abelian_heights_eq_of_sum_lem_16 (σ.A' \ A₁) B C coeff_ne_zero_of_val_lem hC (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b)]
  have hμB : (CoreArithmeticNs1810.ncard_eq_lem B).IsSumLePred20 := AbelianHeightsNs406.abelian_heights_ne_zero_lem_274 hB
  have h_eq_hyp_1180 : (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b) -
      (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P n' b) =
      (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => combinatoricsGraphDef_30 P σ.n b) := by
    have c1 := (hE (CoreArithmeticNs1810.ncard_eq_lem B) (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b) (fun b => absPrimeSpectrumDef q (σ.n q + g) b)
      hμB).2.2.2.2.2
    have c2 := (hE (CoreArithmeticNs1810.ncard_eq_lem B) (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => combinatoricsGraphDef_30 P σ.n b) (fun b => b)
      hμB).2.2.2.2.2
    have z := (hE (CoreArithmeticNs1810.ncard_eq_lem B) (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => (combinatoricsGraphDef_30 P σ.n b, b))
      (fun b => absPrimeSpectrumDef q (σ.n q + g) b) hμB).2.2.2.2.1 (fun _ _ _ _ h => by
        have h2 := (Prod.ext_iff.1 h).2
        simp only at h2 ⊢
        rw [h2])
    have matrix_linear_eq_lem_2540 := CoreArithmeticNs3966.abelian_heights_eq_lem_202 (CoreArithmeticNs1810.ncard_eq_lem B) (fun b => b) (fun b => absPrimeSpectrumDef q (σ.n q + g) b)
      (fun b => combinatoricsGraphDef_30 P σ.n b)
    have cg : (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => (combinatoricsGraphDef_30 P σ.n b, absPrimeSpectrumDef q (σ.n q + g) b)) =
        (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P n' b) := by
      refine CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hE hμB _ _ _ ?_ ?_
      · intro b _ b' _ h
        simp only [Prod.mk.injEq] at h
        rw [hn', abelian_heights_iff_of_prime_spectrum_lem_4 σ.n hq hg]
        exact ⟨h.1, (abelian_heights_iff_of_prime_spectrum_lem_14 q _ b b').1 h.2⟩
      · intro b _ b' _ h
        simp only at h
        rw [hn', abelian_heights_iff_of_prime_spectrum_lem_4 σ.n hq hg] at h
        simp only [Prod.mk.injEq]
        exact ⟨h.1, (abelian_heights_iff_of_prime_spectrum_lem_14 q _ b b').2 h.2⟩
    linarith
  have h_step_hyp_47892 : t₁ + t₂ = 1 := by
    rw [ht₁, ht₂, ← add_div, div_eq_one_iff_eq h_step_hyp_55504]
    have := card_sdiff_add_card_eq_card (filter_subset (fun a => absPrimeSpectrumDef q (σ.n q + g) a = x₀ (combinatoricsGraphDef_30 P σ.n a)) σ.A')
    rw [← hA₁] at this
    exact_mod_cast (by omega : #A₁ + #(σ.A' \ A₁) = #σ.A')
  have h_ne_zero_hyp_280 := (hE (CoreArithmeticNs1810.ncard_eq_lem B) (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => combinatoricsGraphDef_30 P σ.n b)
    (fun b => b) hμB).1
  have core_arithmetic_eq_lem_1284 : κ₂ ≤ t₁ := by rw [ht₁, le_div_iff₀ h_card_lt_hyp_8]; exact hx₀
  show (CoreArithmeticNs1810.ncard_eq_lem s).abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + g) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) ≤ _
  rw [coreArithmeticDef_776]
  rw [h_eq_hyp_8346, h_step_hyp_20486, h_eq_hyp_9536, complex_analytic_lt_lem_18] at h_eq_hyp_1620
  rw [le_div_iff₀ (mul_pos hε hκ₂)]
  set H := (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => absPrimeSpectrumDef q (σ.n q + g) b) (fun b => combinatoricsGraphDef_30 P σ.n b)
  have h_abs_hyp_36 : t₁ * H ≤ (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b) -
      (t₁ * (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P n' b) +
        t₂ * (CoreArithmeticNs1810.ncard_eq_lem B).abelianHeightsDef_846 (fun b => b) (fun b => combinatoricsGraphDef_30 P σ.n b)) := by
    have : t₂ = 1 - t₁ := by linarith
    rw [this, ← h_eq_hyp_1180]
    ring_nf
    linarith
  have h_le_hyp_13568 : κ₂ * H ≤ t₁ * H := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1284 h_ne_zero_hyp_280
  nlinarith [hc1.1, hc3.1, h_eq_hyp_1426.1, h_eq_hyp_3754.1, hb1.2, hb2.2]

end Corollaries.SumProduct.AbelianHeightsLawsNs
