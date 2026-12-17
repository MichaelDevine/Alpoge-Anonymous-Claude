import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

open UniqueFactorizationMonoid in
private def finsetProdDef_24 (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  open scoped Classical in ((normalizedFactors I).filter (fun P => P ∉ S)).prod

private lemma of_ideal_lem_92 {I P : Ideal (𝓞 K)}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : P.IsMaximal := by
  have hpr : P.IsPrime :=
    Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
  have aux_sym_8036 : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  exact Ideal.isMaximal_of_isPrime_of_ne_bot P aux_sym_8036

private lemma eq_of_ideal_finset_lem_5 (S : Finset (Ideal (𝓞 K))) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥)
    (aux_sym_5952 : J ≠ ⊥) : finsetProdDef_24 S (I * J) = finsetProdDef_24 S I * finsetProdDef_24 S J := by
  classical
  unfold finsetProdDef_24
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI aux_sym_5952, Multiset.filter_add,
    Multiset.prod_add]

private lemma ideal_eq_of_finset_lem_3 (S : Finset (Ideal (𝓞 K))) : finsetProdDef_24 S (⊤ : Ideal (𝓞 K)) = ⊤ := by
  classical
  unfold finsetProdDef_24
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

private lemma eq_of_ideal_finset_lem_4 (S : Finset (Ideal (𝓞 K))) {A B : Ideal (𝓞 K)} (hI : A * B ≠ ⊥)
    (hA : AuxNs5840 K S A) (hB : idealFinsetDef_6 K S B) : finsetProdDef_24 S (A * B) = B := by
  classical
  have h_step_37854 : A ≠ ⊥ := by rintro rfl; simp at hI
  have hB0 : B ≠ ⊥ := by rintro rfl; simp at hI
  rw [eq_of_ideal_finset_lem_5 S h_step_37854 hB0]
  have h1 : finsetProdDef_24 S A = ⊤ := by
    unfold finsetProdDef_24
    have : (UniqueFactorizationMonoid.normalizedFactors A).filter (fun P => P ∉ S) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro P hP
      simp only [not_not]
      exact hA P (of_ideal_lem_92 hP)
        (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    simp
  have h2 : finsetProdDef_24 S B = B := by
    unfold finsetProdDef_24
    have : (UniqueFactorizationMonoid.normalizedFactors B).filter (fun P => P ∉ S) =
        UniqueFactorizationMonoid.normalizedFactors B := by
      rw [Multiset.filter_eq_self]
      intro P hP h_step_32314
      exact hB P h_step_32314 (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP))
    rw [this]
    exact Ideal.prod_normalizedFactors_eq_self hB0
  rw [h1, h2, Ideal.top_mul]

private lemma ne_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : finsetProdDef_24 S I ≠ ⊥ := by
  classical
  unfold finsetProdDef_24
  refine Multiset.prod_ne_zero_of_prime _ ?_
  intro P hP
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1

private lemma of_ideal_finset_lem_2 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) : idealFinsetDef_6 K S (finsetProdDef_24 S I) := by
  classical
  intro p hp hle
  unfold finsetProdDef_24 at hle
  obtain ⟨Q, hQ, hQp⟩ := ((hS p hp).isPrime.multiset_prod_le).1 hle
  rw [Multiset.mem_filter] at hQ
  have h_step_30683 := of_ideal_lem_92 hQ.1
  have : Q = p := h_step_30683.eq_of_le (hS p hp).ne_top hQp
  exact hQ.2 (this ▸ hp)

theorem ideal_complex_eq_of_finset_lem (d : aux_sym_851 K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S) :
    ∃ δ : Kˣ →* ℂˣ, ∀ (x : 𝓞 K) (u : Kˣ) (A B : Ideal (𝓞 K)), (u : K) = (x : K) →
      Ideal.span {x} = A * B → AuxNs5840 K S A → idealFinsetDef_6 K S B → (δ u : ℂ) = d.toFun B := by
  classical
  have aux_sym_8036 : ∀ I : Ideal (𝓞 K), d.toFun (finsetProdDef_24 S I) ≠ 0 := by
    intro I h0
    rw [d.eq_zero_iff _ (ne_of_ideal_finset_lem S I), Ideal.isCoprime_iff_sup_eq] at h0
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h0
    exact of_ideal_finset_lem_2 S hS I M (hsupp M hM (le_sup_right.trans hle)) (le_sup_left.trans hle)
  let g : 𝓞 K →* ℂ :=
    { toFun := fun x => if x = 0 then 0 else d.toFun (finsetProdDef_24 S (Ideal.span {x}))
      map_one' := by
        simp only [one_ne_zero, ite_false, Ideal.span_singleton_one, ideal_eq_of_finset_lem_3, d.map_top]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [hx, hy, hxy, ite_false]
        rw [← Ideal.span_singleton_mul_span_singleton,
          eq_of_ideal_finset_lem_5 S (Ideal.span_singleton_eq_bot.not.2 hx) (Ideal.span_singleton_eq_bot.not.2 hy),
          d.map_mul] }
  have hg : ∀ y : nonZeroDivisors (𝓞 K), IsUnit (g y) := by
    intro y
    have hy : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    rw [isUnit_iff_ne_zero]
    show (if (y : 𝓞 K) = 0 then 0 else d.toFun (finsetProdDef_24 S (Ideal.span {(y : 𝓞 K)}))) ≠ 0
    simp only [hy, ↓reduceIte]
    exact aux_sym_8036 _
  let F : K →* ℂ := (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift hg
  refine ⟨Units.map F, ?_⟩
  intro x u A B h_step_54074 hAB hA hB
  have hx : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using h_step_54074)
  have h_step_26873 : Ideal.span {x} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  rw [Units.coe_map, h_step_54074, RingOfIntegers.coe_eq_algebraMap]
  have hF : F (algebraMap (𝓞 K) K x) = g x :=
    (IsLocalization.toLocalizationMap (nonZeroDivisors (𝓞 K)) K).lift_eq hg x
  rw [hF]
  show (if x = 0 then 0 else d.toFun (finsetProdDef_24 S (Ideal.span {x}))) = d.toFun B
  simp only [hx, ↓reduceIte]
  rw [hAB, eq_of_ideal_finset_lem_4 S (hAB ▸ h_step_26873) hA hB]

end

end AuxNs288.AuxNs3937.AuxNs1215
