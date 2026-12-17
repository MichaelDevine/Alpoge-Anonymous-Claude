import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem ideal_ne_of_complex_prod_lem (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_step_26873 : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      idealComplexProdDef_2 K M χ (Ideal.span {a}) =
        ∏ v ∈ placeAlgHomFinsetDef K M, complexDef_348 (embedding_of_isReal v.2 (a : K))) :
    ∃ c : aux_sym_851 K, c.modulus = m ∧ c.aux_sym_4017 = placeAlgHomFinsetDef K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then idealComplexProdDef_2 K M χ I else 0 := by
  classical
  have aux_sym_1515 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → idealComplexProdDef_2 K M χ I ≠ 0 := by
    intro I _ _ h
    have := norm_eq_of_ideal_complex_lem (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then idealComplexProdDef_2 K M χ I else 0
    modulus := m
    aux_sym_4017 := placeAlgHomFinsetDef K M
    aux_sym_10837 := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact eq_of_complex_lem_1106 χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases aux_sym_5952 : J = ⊥
    · subst aux_sym_5952; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact aux_sym_5952 h
    by_cases h_step_51065 : IsCoprime I m
    · by_cases h_step_15598 : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left h_step_51065 h_step_15598
        simp only [ne_eq, hI, aux_sym_5952, hIJ, not_false_eq_true, h_step_51065, h_step_15598, hc, and_self, ite_true]
        exact eq_of_ideal_complex_lem_7 χ hI aux_sym_5952
      · have hc : ¬ IsCoprime (I * J) m := fun h => h_step_15598 (IsCoprime.of_mul_left_right h)
        simp [aux_sym_5952, h_step_15598, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => h_step_51065 (IsCoprime.of_mul_left_left h)
      simp [hI, h_step_51065, hc]
  · intro I
    split_ifs
    · exact (norm_eq_of_ideal_complex_lem χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact aux_sym_1515 I hI hc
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
    exact h_step_26873 a ha ham

end

end AuxNs428

end AuxNs3766

end AuxNs288
