module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.AbelianHeights.AbelianHeightsNs440AbelianHeightsEq
public import Proofs.AbelianHeights.AbelianHeightsNs442AbelianHeightsEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3966CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.CoreArithmetic.CoreArithmeticNs3474SumMem1110

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs406
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem abelian_heights_iff_of_prime_spectrum_lem_10 (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) a = combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) a' ↔
      combinatoricsGraphDef_30 P n a = combinatoricsGraphDef_30 P n a' ∧ a - a' ∈ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨AbelianHeightsNs440.abelian_heights_eq_of_prime_spectrum_lem_26 P hle h, ?_⟩
    have h' := congrFun h q
    rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q' _ a a' hq']
      by_cases h_step_hyp_62604 : q' = q
      · subst h_step_hyp_62604
        simpa using hx
      · have h' := congrFun h q'
        rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q' _ a a' hq'] at h'
        simpa [Function.update_of_ne h_step_hyp_62604] using h'
    · simp [combinatoricsGraphDef_30, hq']

theorem abelian_heights_eq_of_prime_spectrum_lem_52 (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : combinatoricsGraphDef_30 P n a = combinatoricsGraphDef_30 P n a') :
    combinatoricsGraphDef_30 P n (s - a) = combinatoricsGraphDef_30 P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q _ _ _ hq]
    have h' := congrFun h q
    rw [AbelianHeightsNs542.abelian_heights_iff_of_prime_spectrum_lem_16 q _ a a' hq] at h'
    have := (AbelianHeightsNs542.abelianHeightsDef_676 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [combinatoricsGraphDef_30, hq]

abbrev primeSpectrumDef_20 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) :=
  QuotientAddGroup.mk a

theorem abelian_heights_iff_of_prime_spectrum_lem_6 (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    primeSpectrumDef_20 n q a = primeSpectrumDef_20 n q a' ↔ a - a' ∈ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) := by
  rw [primeSpectrumDef_20, primeSpectrumDef_20, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem abelian_heights_eq_of_prime_spectrum_lem_56 {Ω β : Type} (hL : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.abelianHeightsDef_846 a (fun ω => (Y₀ ω, combinatoricsGraphDef_30 P n (a ω))) -
        μ.abelianHeightsDef_846 a (fun ω => (Y₀ ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (a ω))) =
      μ.abelianHeightsDef_846 (fun ω => primeSpectrumDef_20 n q (a ω)) (fun ω => (Y₀ ω, combinatoricsGraphDef_30 P n (a ω))) := by
  set x : Ω → K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) := fun ω => primeSpectrumDef_20 n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, combinatoricsGraphDef_30 P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, combinatoricsGraphDef_30 P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.abelianHeightsDef_846 a Y = μ.abelianHeightsDef_846 (fun ω => (a ω, x ω)) Y := by
    refine CoreArithmeticNs3966.core_arithmetic_eq_lem_11996 hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.abelianHeightsDef_846 a (fun ω => (Y ω, x ω)) = μ.abelianHeightsDef_846 a Y' := by
    refine CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (abelian_heights_iff_of_prime_spectrum_lem_10 P n hq _ _).2 ⟨h.1.2, (abelian_heights_iff_of_prime_spectrum_lem_6 n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (abelian_heights_iff_of_prime_spectrum_lem_10 P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (abelian_heights_iff_of_prime_spectrum_lem_6 n q _ _).2 hr.2⟩
  linarith

theorem abelian_heights_ne_zero_lem_274 {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => by simp [CoreArithmeticNs1810.ncard_eq_lem], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [CoreArithmeticNs1810.ncard_eq_lem, this]

theorem core_arithmetic_eq_lem_6750 {Ω₁ Ω₂ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (E : Ω₁ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.1) = μ₁.normDef_24 E := by
  rw [CoreArithmeticNs3474.sum_mem_lem_1110]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem core_arithmetic_eq_lem_1618 {Ω₁ Ω₂ : Type} (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (E : Ω₂ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => E ω.2) = μ₂.normDef_24 E := by
  rw [CoreArithmeticNs3474.sum_mem_lem_1110]
  unfold CoreArithmeticNs1810.normDef_24
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem abelian_heights_eq_lem_2224 {Ω α β : Type} (hL : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β) :
    μ.abelianHeightsDef_846 X Y = μ.abelianHeightsDef_846 X (fun ω => ((), Y ω)) :=
  CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem abelian_heights_lt_of_prime_spectrum_lem_6 (hL : IsLogEqZeroPred) {ε κ κ' : ℝ} (hA : IsAbelianHeightsNePred8 ε κ) (A B C : Finset K) (σ : MatrixLinearStateNs K)
    (R₀ : ℕ) (hσ : σ.IsAbelianHeightsExistsPred174 P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((CoreArithmeticNs1810.ncard_eq_lem σ.A').sum_prod_mem_of_mvpoly_poly_lem (CoreArithmeticNs1810.ncard_eq_lem B)).IsSumEqPred fun ω => (ω.1 + ω.2, combinatoricsGraphDef_30 P σ.n ω.1)).normDef_24
      fun p => p.1.1 - p.2.1 ∉ AbelianHeightsNs542.abelianHeightsDef_676 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := CoreArithmeticNs1810.ncard_eq_lem σ.A'
  set μ₂ := CoreArithmeticNs1810.ncard_eq_lem B
  set L := CoreArithmeticNs1810.ncard_eq_lem (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.IsSumLePred20 := abelian_heights_ne_zero_lem_274 hσ.1.2.1
  have h₂ : μ₂.IsSumLePred20 := abelian_heights_ne_zero_lem_274 hB
  have h_prod_le_hyp_18 : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumLePred20 := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ (fun _ => True)
    simp only [CoreArithmeticNs1810.normDef_24, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have h_step_hyp_4766 : L.IsSumLePred20 := abelian_heights_ne_zero_lem_274 (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, combinatoricsGraphDef_30 P n ω.1) with hW
  set x : K → K ⧸ AbelianHeightsNs542.abelianHeightsDef_676 q (n q + 1) := primeSpectrumDef_20 n q with hx
  have hlt := AbelianHeightsNs442.abelian_heights_lt_of_prime_spectrum_lem P A B C σ ε κ' R₀ hσ hq
  have h_step_hyp_22378 : σ.IsLogPrimeEqPred P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : MatrixLinearStateNs K).IsLogPrimeEqPred P B C =
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => x ω.1) W := by
    have e₁ : L.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P n ω.1)) =
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, combinatoricsGraphDef_30 P n ω.1)) :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_3674 σ.A' B C hC fun matrixLinearDef_184 => E (matrixLinearDef_184.1, (matrixLinearDef_184.1 + matrixLinearDef_184.2, combinatoricsGraphDef_30 P n matrixLinearDef_184.1))
    have e₂ : L.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P n' ω.1)) =
        (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2, combinatoricsGraphDef_30 P n' ω.1)) :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_3674 σ.A' B C hC fun matrixLinearDef_184 => E (matrixLinearDef_184.1, (matrixLinearDef_184.1 + matrixLinearDef_184.2, combinatoricsGraphDef_30 P n' matrixLinearDef_184.1))
    have e₃ := abelian_heights_eq_of_prime_spectrum_lem_56 P hL h_prod_le_hyp_18 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [MatrixLinearStateNs.IsLogPrimeEqPred, MatrixLinearStateNs.schemes_curves_eq_lem_2]
    linarith
  have h_eq_hyp_8346 : σ.tensorLiouvilleDef_76 P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : MatrixLinearStateNs K).tensorLiouvilleDef_76 P B C =
      μ₁.abelianHeightsDef_846 x (combinatoricsGraphDef_30 P n) + μ₂.abelianHeightsDef_846 x (combinatoricsGraphDef_30 P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P m ω.1) = μ₁.abelianHeightsDef_846 (fun a => a) (combinatoricsGraphDef_30 P m) :=
      fun m => CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _ fun E => by
        rw [CoreArithmeticNs616.core_arithmetic_eq_lem_3674 σ.A' B C hC fun matrixLinearDef_184 => E (matrixLinearDef_184.1, combinatoricsGraphDef_30 P m matrixLinearDef_184.1)]
        exact core_arithmetic_eq_lem_6750 μ₁ μ₂ h₂ fun a => E (a, combinatoricsGraphDef_30 P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P m ω.2.1) = μ₂.abelianHeightsDef_846 (fun b => b) (combinatoricsGraphDef_30 P m) :=
      fun m => CoreArithmeticNs616.core_arithmetic_eq_lem_7692 _ _ _ _ _ _ fun E => by
        rw [CoreArithmeticNs616.core_arithmetic_eq_lem_3674 σ.A' B C hC fun matrixLinearDef_184 => E (matrixLinearDef_184.2, combinatoricsGraphDef_30 P m matrixLinearDef_184.2)]
        exact core_arithmetic_eq_lem_1618 μ₁ μ₂ h₁ fun b => E (b, combinatoricsGraphDef_30 P m b)
    have matrix_linear_eq_lem_13958 := abelian_heights_eq_of_prime_spectrum_lem_56 P hL h₁ n hq (fun a => a) (fun _ => ())
    have artin_galois_le_lem_2990 := abelian_heights_eq_of_prime_spectrum_lem_56 P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← abelian_heights_eq_lem_2224 hL h₁, ← abelian_heights_eq_lem_2224 hL h₁, ← abelian_heights_eq_lem_2224 hL h₁] at matrix_linear_eq_lem_13958
    rw [← abelian_heights_eq_lem_2224 hL h₂, ← abelian_heights_eq_lem_2224 hL h₂, ← abelian_heights_eq_lem_2224 hL h₂] at artin_galois_le_lem_2990
    simp only [MatrixLinearStateNs.tensorLiouvilleDef_76, MatrixLinearStateNs.schemes_curves_eq_lem_2]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have diff_det_eq_of_matrix_lem_6 : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (combinatoricsGraphDef_30 P n ω.1, combinatoricsGraphDef_30 P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : combinatoricsGraphDef_30 P n ω.2 = combinatoricsGraphDef_30 P n ω'.2 := by
      rw [hb, hb', h.1]
      exact abelian_heights_eq_of_prime_spectrum_lem_52 P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, primeSpectrumDef_20, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ AbelianHeightsNs542.abelianHeightsDef_676 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, abelian_heights_iff_of_prime_spectrum_lem_6])
  by_contra hle
  push Not at hle
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12] at hle
  have h_step_hyp_36432 := hA μ₁ μ₂ x (combinatoricsGraphDef_30 P n) x (combinatoricsGraphDef_30 P n) W h₁ h₂ diff_det_eq_of_matrix_lem_6 hle
  rw [← h_step_hyp_22378, ← h_eq_hyp_8346] at h_step_hyp_36432
  linarith

end Corollaries.SumProduct.AbelianHeightsNs406
