import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40

namespace Deduction

namespace ArtinGaloisNs1706

namespace ArtinGaloisNs86

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem ideal_coprime_ne_of_prod_lem (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_mem_hyp_2074 : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      idealIdealDef_26 K M χ (Ideal.span {a}) =
        ∏ v ∈ IsInfPlaceIdealExistsPred K M, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K))) :
    ∃ c : ZetaLSeriesNs6 K, c.modulus = m ∧ c.inf_place_fld = IsInfPlaceIdealExistsPred K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then idealIdealDef_26 K M χ I else 0 := by
  classical
  have zmodDef_48 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → idealIdealDef_26 K M χ I ≠ 0 := by
    intro I _ _ h
    have := norm_eq_of_ideal_lem_2 (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then idealIdealDef_26 K M χ I else 0
    modulus := m
    inf_place_fld := IsInfPlaceIdealExistsPred K M
    val_fld_6644 := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact ideal_ne_lem_40 χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases matrix_eq_zero_lem_168 : J = ⊥
    · subst matrix_eq_zero_lem_168; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact matrix_eq_zero_lem_168 h
    by_cases h_mem_hyp_3966 : IsCoprime I m
    · by_cases h_step_hyp_17692 : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left h_mem_hyp_3966 h_step_hyp_17692
        simp only [ne_eq, hI, matrix_eq_zero_lem_168, hIJ, not_false_eq_true, h_mem_hyp_3966, h_step_hyp_17692, hc, and_self, ite_true]
        exact artin_galois_eq_of_ideal_lem_72 χ hI matrix_eq_zero_lem_168
      · have hc : ¬ IsCoprime (I * J) m := fun h => h_step_hyp_17692 (IsCoprime.of_mul_left_right h)
        simp [matrix_eq_zero_lem_168, h_step_hyp_17692, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => h_mem_hyp_3966 (IsCoprime.of_mul_left_left h)
      simp [hI, h_mem_hyp_3966, hc]
  · intro I
    split_ifs
    · exact (norm_eq_of_ideal_lem_2 χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact zmodDef_48 I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact h_mem_hyp_2074 a ha ham

end

end ArtinGaloisNs86

end ArtinGaloisNs1706

end Deduction
