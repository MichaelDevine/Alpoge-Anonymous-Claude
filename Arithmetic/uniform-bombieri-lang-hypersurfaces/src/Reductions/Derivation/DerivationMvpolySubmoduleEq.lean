import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationMvpolyLinearMapEq
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationSubmoduleIdeal3

namespace AuxNs6572
namespace AuxNs1605

private theorem sum_eq_of_derivation_lem_32 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem eq_of_derivation_lem_45 {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem mem_of_ideal_lem_45
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_step_53039 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (aux_sym_5952 : Ideal.span {aux_sym_271 k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (idealDef_67 k J) ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    derivationDef_29 k ι S₁ i g ∈ L ⊔ L' := by
  have h_step_48530 : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      derivationDef_29 k ι S₁ i x ∈ Ideal.span {aux_sym_271 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : derivationDef_29 k ι S₁ i (φ f)
        = aux_sym_271 k ι S₁ s * φ (derivationDef_29 k ι S i f) :=
      aux_eq_lem_9614 k ι S S₁ φ T s aux_sym_7472 hs hout i h_step_53039 his f
    have h2 : φ (derivationDef_29 k ι S i f) ∈ Ideal.map φ (idealDef_67 k J) :=
      Ideal.mem_map_of_mem φ
        (mem_of_derivation_ideal_lem_9 k J (derivationDef_29 k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have h_step_13020 : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [h_step_48530, ← aux_sym_5952]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : aux_sym_271 k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [h_step_48530, ← aux_sym_5952]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := mem_of_derivation_ideal_lem_21 (derivationDef_29 k ι S₁ i) h_step_13020 hgen hmem
  have h_step_12033 : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s) = 0 :=
    aux_eq_zero_lem_1106 k ι S₁ i s his
  have h_step_6988 : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, h_step_12033, smul_zero, smul_zero]
  have aux_sym_4200 : derivationDef_29 k ι S₁ i (aux_sym_271 k ι S₁ s ^ (c + 1) * g)
      = aux_sym_271 k ι S₁ s ^ (c + 1) * derivationDef_29 k ι S₁ i g := by
    rw [Derivation.leibniz, h_step_6988, smul_zero, add_zero, smul_eq_mul]
  rw [aux_sym_4200] at key
  obtain ⟨w, hw, h_step_52580⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : aux_sym_271 k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (derivationDef_29 k ι S₁ i g - w) * aux_sym_271 k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -h_step_52580
  have h1 : derivationDef_29 k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : derivationDef_29 k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem ideal_le_lem_16 [Fintype ι]
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_step_53039 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (aux_sym_5952 : Ideal.map φ J ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (idealDef_18 k (Ideal.span {aux_sym_271 k ι S i}) J)
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (m - 1)}
          * idealDef_18 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h_step_47790 : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = aux_sym_271 k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (aux_sym_5952 (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      derivationDef_29 k ι S₁ j ∈ derivationSubmoduleIdealDef_2 k (Ideal.span {aux_sym_271 k ι S₁ i}) := by
    intro j hj
    rw [ideal_iff_of_derivation_lem]
    rw [aux_eq_zero_lem_1106 k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have h_step_31431 : (aux_sym_271 k ι S₁ i) • derivationDef_29 k ι S₁ i
      ∈ derivationSubmoduleIdealDef_2 k (Ideal.span {aux_sym_271 k ι S₁ i}) :=
    mem_of_derivation_ideal_lem k (Ideal.span {aux_sym_271 k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (derivationDef_29 k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, iff_of_ideal_lem_33]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_step_47790 f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨aux_sym_271 k ι S₁ s * f₁, ?_, ?_⟩
    · exact le_of_ideal_lem_81 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := h_step_47790 f hf
    have hpd : ∀ j : ι, j ≠ i →
        derivationDef_29 k ι S₁ j f₁ ∈ idealDef_18 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ := by
      intro j hj
      exact mem_of_derivation_ideal_lem_5 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁
        (derivationDef_29 k ι S₁ j) (htan j hj) hf₁
    have h_step_35823 : aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i f₁
        ∈ idealDef_18 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ := by
      have h := mem_of_derivation_ideal_lem_5 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁
        ((aux_sym_271 k ι S₁ i) • derivationDef_29 k ι S₁ i) h_step_31431 hf₁
      rwa [eq_of_derivation_lem_45] at h
    have h_step_44711 : D (aux_sym_271 k ι S i) ∈ Ideal.span {aux_sym_271 k ι S i} :=
      (ideal_iff_of_derivation_lem k (aux_sym_271 k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h_step_44711
    have hDf : φ (D f) = ∑ j : ι, φ (D (aux_sym_271 k ι S j)) * φ (derivationDef_29 k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (aux_sym_271 k ι S j) * derivationDef_29 k ι S j f := by
        conv_lhs => rw [sum_eq_of_derivation_lem_4 k ι S D]
        rw [sum_eq_of_derivation_lem_32]
        exact Finset.sum_congr rfl (fun j _ => eq_of_derivation_lem_45 _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (derivationDef_29 k ι S i f)
          = aux_sym_271 k ι S₁ s ^ e * derivationDef_29 k ι S₁ i f₁ :=
        aux_eq_lem_4744 k ι S S₁ φ T s aux_sym_7472 hs hout hnzd i h_step_53039 his f f₁ e hfe
      have h2 : φ (D (aux_sym_271 k ι S i)) = φ a * (aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s) := by
        rw [← ha, map_mul, aux_sym_7472 i h_step_53039 his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * aux_sym_271 k ι S₁ s * (aux_sym_271 k ι S₁ i * derivationDef_29 k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ h_step_35823, by ring⟩
    · have h_step_2030 : φ (derivationDef_29 k ι S j f)
          ∈ Ideal.span {aux_sym_271 k ι S₁ s ^ e}
              * idealDef_18 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ := by
        by_cases h_step_23378 : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := sum_eq_lem_832 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 hnzd f f₁ e hfe
            have h_step_42392 : aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, aux_sym_271 k ι S₁ l * derivationDef_29 k ι S₁ l f₁
                ∈ idealDef_18 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (le_of_ideal_lem_81 k (Ideal.span {aux_sym_271 k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact h_step_35823
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, h_step_42392, rfl⟩
          · have h1 :=
              aux_eq_lem_4744 k ι S S₁ φ T s aux_sym_7472 hs hout hnzd j h_step_23378 hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            aux_eq_lem_1968 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 j h_step_23378 f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨aux_sym_271 k ι S₁ s * derivationDef_29 k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ h_step_2030

theorem ideal_le_lem_31 [Fintype ι]
    (aux_sym_7472 : ∀ i ∈ T, i ≠ s → φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i * aux_sym_271 k ι S₁ s)
    (hs : φ (aux_sym_271 k ι S s) = aux_sym_271 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (aux_sym_271 k ι S i) = aux_sym_271 k ι S₁ i)
    (h_step_53037 : s ∈ T) (hnzd : aux_sym_271 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (h_step_53039 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (aux_sym_5952 : Ideal.map φ J ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (idealDef_24 k (Ideal.span {aux_sym_271 k ι S i}) j J)
      ≤ Ideal.span {aux_sym_271 k ι S₁ s ^ (m - j)}
          * idealDef_24 k (Ideal.span {aux_sym_271 k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [eq_of_ideal_lem_109, eq_of_ideal_lem_109, Nat.sub_zero]
      exact aux_sym_5952
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := ideal_le_lem_16 k ι S S₁ φ T s aux_sym_7472 hs hout h_step_53037 hnzd i h_step_53039 his
        (idealDef_24 k (Ideal.span {aux_sym_271 k ι S i}) j J)
        (idealDef_24 k (Ideal.span {aux_sym_271 k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [eq_of_ideal_lem_15, eq_of_ideal_lem_15]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end AuxNs1605
end AuxNs6572
