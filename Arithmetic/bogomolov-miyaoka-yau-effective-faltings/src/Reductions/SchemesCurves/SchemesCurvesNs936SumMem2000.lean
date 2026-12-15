import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

private theorem sum_mem_lem_2000 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem schemes_curves_eq_lem_242 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem schemes_curves_prop_of_ideal_lem_234
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_hyp_4128 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (matrix_eq_zero_lem_168 : Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (idealIdealDef_28 k J) ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    schemesCurvesDef_188 k ι S₁ i g ∈ L ⊔ L' := by
  have h_ideal_hyp_124 : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      schemesCurvesDef_188 k ι S₁ i x ∈ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : schemesCurvesDef_188 k ι S₁ i (φ f)
        = artinGaloisDef_50 k ι S₁ s * φ (schemesCurvesDef_188 k ι S i f) :=
      schemes_curves_eq_lem_2392 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout i h_mem_hyp_4128 his f
    have h2 : φ (schemesCurvesDef_188 k ι S i f) ∈ Ideal.map φ (idealIdealDef_28 k J) :=
      Ideal.mem_map_of_mem φ
        (schemes_curves_mem_of_ideal_lem_52 k J (schemesCurvesDef_188 k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have h_step_hyp_14776 : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [h_ideal_hyp_124, ← matrix_eq_zero_lem_168]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : artinGaloisDef_50 k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [h_ideal_hyp_124, ← matrix_eq_zero_lem_168]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := schemes_curves_mem_of_ideal_lem_112 (schemesCurvesDef_188 k ι S₁ i) h_step_hyp_14776 hgen hmem
  have h_step_hyp_13630 : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s) = 0 :=
    schemes_curves_eq_zero_lem_90 k ι S₁ i s his
  have h_step_hyp_7952 : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, h_step_hyp_13630, smul_zero, smul_zero]
  have matrix_linear_eq_lem_5150 : schemesCurvesDef_188 k ι S₁ i (artinGaloisDef_50 k ι S₁ s ^ (c + 1) * g)
      = artinGaloisDef_50 k ι S₁ s ^ (c + 1) * schemesCurvesDef_188 k ι S₁ i g := by
    rw [Derivation.leibniz, h_step_hyp_7952, smul_zero, add_zero, smul_eq_mul]
  rw [matrix_linear_eq_lem_5150] at key
  obtain ⟨w, hw, h_eq_hyp_9176⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : artinGaloisDef_50 k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (schemesCurvesDef_188 k ι S₁ i g - w) * artinGaloisDef_50 k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -h_eq_hyp_9176
  have h1 : schemesCurvesDef_188 k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : schemesCurvesDef_188 k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem schemes_curves_prop_of_ideal_lem_100 [Fintype ι]
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_hyp_4128 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (matrix_eq_zero_lem_168 : Ideal.map φ J ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S i}) J)
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (m - 1)}
          * IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h_iff_hyp_98 : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = artinGaloisDef_50 k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (matrix_eq_zero_lem_168 (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      schemesCurvesDef_188 k ι S₁ j ∈ submoduleIdealDef k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) := by
    intro j hj
    rw [ideal_iff_lem_66]
    rw [schemes_curves_eq_zero_lem_90 k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have h_step_hyp_35628 : (artinGaloisDef_50 k ι S₁ i) • schemesCurvesDef_188 k ι S₁ i
      ∈ submoduleIdealDef k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) :=
    matrix_linear_mem_of_ideal_lem k (Ideal.span {artinGaloisDef_50 k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (schemesCurvesDef_188 k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, matrix_linear_iff_of_ideal_lem_22]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_iff_hyp_98 f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨artinGaloisDef_50 k ι S₁ s * f₁, ?_, ?_⟩
    · exact ideal_le_lem_114 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_iff_hyp_98 f hf
    have hpd : ∀ j : ι, j ≠ i →
        schemesCurvesDef_188 k ι S₁ j f₁ ∈ IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ := by
      intro j hj
      exact matrix_linear_mem_of_ideal_lem_24 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁
        (schemesCurvesDef_188 k ι S₁ j) (htan j hj) hf₁
    have h_step_hyp_40556 : artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i f₁
        ∈ IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ := by
      have h := matrix_linear_mem_of_ideal_lem_24 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁
        ((artinGaloisDef_50 k ι S₁ i) • schemesCurvesDef_188 k ι S₁ i) h_step_hyp_35628 hf₁
      rwa [schemes_curves_eq_lem_242] at h
    have h_le_hyp_12454 : D (artinGaloisDef_50 k ι S i) ∈ Ideal.span {artinGaloisDef_50 k ι S i} :=
      (ideal_iff_lem_66 k (artinGaloisDef_50 k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h_le_hyp_12454
    have hDf : φ (D f) = ∑ j : ι, φ (D (artinGaloisDef_50 k ι S j)) * φ (schemesCurvesDef_188 k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (artinGaloisDef_50 k ι S j) * schemesCurvesDef_188 k ι S j f := by
        conv_lhs => rw [schemes_curves_prop_of_sum_lem_6 k ι S D]
        rw [sum_mem_lem_2000]
        exact Finset.sum_congr rfl (fun j _ => schemes_curves_eq_lem_242 _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (schemesCurvesDef_188 k ι S i f)
          = artinGaloisDef_50 k ι S₁ s ^ e * schemesCurvesDef_188 k ι S₁ i f₁ :=
        schemes_curves_eq_lem_1130 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout hnzd i h_mem_hyp_4128 his f f₁ e hfe
      have h2 : φ (D (artinGaloisDef_50 k ι S i)) = φ a * (artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s) := by
        rw [← ha, map_mul, core_arithmetic_prop_lem_2620 i h_mem_hyp_4128 his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * artinGaloisDef_50 k ι S₁ s * (artinGaloisDef_50 k ι S₁ i * schemesCurvesDef_188 k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ h_step_hyp_40556, by ring⟩
    · have h_eq_hyp_322 : φ (schemesCurvesDef_188 k ι S j f)
          ∈ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ e}
              * IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ := by
        by_cases h_step_hyp_26426 : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := schemes_curves_eq_lem_3676 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 hnzd f f₁ e hfe
            have h_step_hyp_47926 : artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, artinGaloisDef_50 k ι S₁ l * schemesCurvesDef_188 k ι S₁ l f₁
                ∈ IsIdealAbsIdealExistsPred k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (ideal_le_lem_114 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact h_step_hyp_40556
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, h_step_hyp_47926, rfl⟩
          · have h1 :=
              schemes_curves_eq_lem_1130 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout hnzd j h_step_hyp_26426 hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            schemes_curves_eq_lem_442 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 j h_step_hyp_26426 f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨artinGaloisDef_50 k ι S₁ s * schemesCurvesDef_188 k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ h_eq_hyp_322

theorem schemes_curves_prop_of_ideal_lem_226 [Fintype ι]
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ T, i ≠ s → φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i * artinGaloisDef_50 k ι S₁ s)
    (hs : φ (artinGaloisDef_50 k ι S s) = artinGaloisDef_50 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S₁ i)
    (h_sum_hyp_338 : s ∈ T) (hnzd : artinGaloisDef_50 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_mem_hyp_4128 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (matrix_eq_zero_lem_168 : Ideal.map φ J ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (idealAbsDef_10 k (Ideal.span {artinGaloisDef_50 k ι S i}) j J)
      ≤ Ideal.span {artinGaloisDef_50 k ι S₁ s ^ (m - j)}
          * idealAbsDef_10 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [ideal_eq_lem_488, ideal_eq_lem_488, Nat.sub_zero]
      exact matrix_eq_zero_lem_168
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := schemes_curves_prop_of_ideal_lem_100 k ι S S₁ φ T s core_arithmetic_prop_lem_2620 hs hout h_sum_hyp_338 hnzd i h_mem_hyp_4128 his
        (idealAbsDef_10 k (Ideal.span {artinGaloisDef_50 k ι S i}) j J)
        (idealAbsDef_10 k (Ideal.span {artinGaloisDef_50 k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [matrix_linear_eq_of_ideal_lem_18, matrix_linear_eq_of_ideal_lem_18]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end SchemesCurvesNs228
end SchemesCurvesNs936
