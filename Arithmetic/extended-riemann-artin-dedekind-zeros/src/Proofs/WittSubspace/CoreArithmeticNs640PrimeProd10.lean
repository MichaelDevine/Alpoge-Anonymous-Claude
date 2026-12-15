import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def primeProdDef_10 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma witt_subspace_prop_of_ideal_lem_4 {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have coeff_ne_zero_of_val_lem : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P coeff_ne_zero_of_val_lem

private lemma witt_subspace_eq_of_ideal_lem_22 (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ≠ ⊥) : primeProdDef_10 S (I * J) = primeProdDef_10 S I * primeProdDef_10 S J := by
  classical
  unfold primeProdDef_10
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI matrix_eq_zero_lem_168, Multiset.filter_add,
    Multiset.prod_add]

private lemma ideal_ne_lem_24 (S : Finset (Ideal (𝓞 K))) : primeProdDef_10 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold primeProdDef_10
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma witt_subspace_eq_of_ideal_lem_18 (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : LinearRecurrenceNs148 K S A) (hB : IsIdealIdealLePred2 K S B) : primeProdDef_10 S (A * B) = B := by
  classical
  have h_ne_zero_hyp_1368 : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [witt_subspace_eq_of_ideal_lem_22 S h_ne_zero_hyp_1368 hB0]
  have h1 : primeProdDef_10 S A = ⊤ := by
    unfold primeProdDef_10
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (witt_subspace_prop_of_ideal_lem_4 hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : primeProdDef_10 S B = B := by
    unfold primeProdDef_10
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP h_step_hyp_36616
      exact hB P h_step_hyp_36616 (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma ideal_ne_lem (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : primeProdDef_10 S I ≠ ⊥ := by
  classical
  unfold primeProdDef_10
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma witt_subspace_prop_of_ideal_lem_6 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : IsIdealIdealLePred2 K S (primeProdDef_10 S I) := by
  classical
  intro p hp hle
  unfold primeProdDef_10 at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have h_eq_hyp_5318 := witt_subspace_prop_of_ideal_lem_4 hQ.1
  have : Q = p := h_eq_hyp_5318.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem ideal_eq_lem_332 (d : ZetaLSeriesNs6 K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → LinearRecurrenceNs148 K S A → IsIdealIdealLePred2 K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have coeff_ne_zero_of_val_lem : ∀ I : Ideal (𝓞 K), d.toFun (primeProdDef_10 S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (ideal_ne_lem S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact witt_subspace_prop_of_ideal_lem_6 S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (primeProdDef_10 S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, ideal_ne_lem_24, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          witt_subspace_eq_of_ideal_lem_22 S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (primeProdDef_10 S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact coeff_ne_zero_of_val_lem _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B h_step_hyp_61118 hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using h_step_hyp_61118)
  have h_mem_hyp_2074 : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, h_step_hyp_61118, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (primeProdDef_10 S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, witt_subspace_eq_of_ideal_lem_18 S (hAB ▸ h_mem_hyp_2074) hA hB]

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
