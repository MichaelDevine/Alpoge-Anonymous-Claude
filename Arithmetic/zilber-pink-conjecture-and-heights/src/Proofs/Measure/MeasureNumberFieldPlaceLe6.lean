import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9
import Proofs.Measure.MeasureNumberFieldPlaceEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq46
import Proofs.Measure.MeasureNumberFieldPlaceEq9
import Proofs.Measure.MeasureNumberFieldPlace16
import Proofs.Measure.MeasureNumberFieldPlaceNeZero6
import Proofs.Measure.MeasurableMeasureIntegrable131

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_sum_le_of_place_lem_2 (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖complexNormSumDef_7 (S : Set K) (fun b ↦ W b * aux_sym_2475 A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have aux_sym_2202 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * aux_sym_2475 A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have h_step_56076 : ‖aux_sym_2475 A (a : K)‖ = 1 := by
      unfold aux_sym_2475
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold complexDef_348
      split_ifs <;> simp
    rw [norm_mul, norm_mul, h_step_56076, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have h_step_884 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) aux_sym_2202 (hsum.mul_left B)
  unfold complexNormSumDef_7
  calc _ ≤ _ := norm_tsum_le_tsum_norm h_step_884
    _ ≤ _ := h_step_884.tsum_le_tsum aux_sym_2202 (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem place_submodule_ne_zero_of_number_field_lem (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * aux_sym_2475 A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * placeComplexFinsetDef_6 A s * complexNormSumDef_7 (Λ : Set K) (fun a ↦ w a * aux_sym_2475 A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * placeComplexFinsetDef_6 A s * complexNormSumDef_7 (aux_decl_175 (M : Set K))
            (fun b ↦ aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * aux_sym_2475 A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖complexNormSumDef_7 (aux_decl_175 (M : Set K))
            (fun b ↦ aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * aux_sym_2475 A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (aux_sym_1128 K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM h_step_8671 hper hw hunit
  obtain ⟨M', h_step_42814, hM'⟩ := aux_ne_zero_lem_1023 M hM
  set ŵ := aux_sym_2490 (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with h_step_27583
  have h_step_26669 : ∀ b, ‖ŵ b‖ ≤ B := submodule_norm_le_of_complex_lem Λ M w B hw
  have h_step_24060 : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * aux_sym_2475 A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ aux_decl_175 (M : Set K) := by rw [← hM']; exact hb
    exact aux_sym_9062 Λ M hM h_step_8671 A w hper hunit ε b hb'
  obtain ⟨P, hPf, h_step_38128, h_step_13890, hPε, h_step_49272, h_step_6128⟩ :=
    submodule_complex_eq_of_place_lem Λ M hΛ hM h_step_8671 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have aux_sym_7270 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, h_step_49272]; exact norm_exp_le_of_place_lem_3 Λ hΛ w B hw A
  have aux_sym_4448 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [h_step_38128, h_step_6128, ← hM']; exact norm_exp_le_of_place_lem_3 M' h_step_42814 ŵ B h_step_26669 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [h_step_13890]; simp [placeFinrankFinsetDef]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [h_step_49272, h_step_6128]; simp [auxDef_348, hA']
  obtain ⟨E, Ê, hE, h_step_53101, h_step_47734, h_step_2682, hFE, h_step_4308, h_step_37320, C, hC⟩ :=
    AuxNs130.complex_deriv_lem_98 P (Module.finrank ℚ K) hn A.card hk h0 aux_sym_7270 aux_sym_4448
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with h_step_37963
  have aux_sym_9197 : C1 ≠ 0 := by
    rw [h_step_37963]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, h_step_53101.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := finrank_complex_of_place_lem Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [h_step_47734 s hs, hPf, h_step_49272]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = placeFinrankComplexDef K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := finrank_complex_of_place_lem M' h_step_42814 ŵ B h_step_26669 A h_step_24060 s hs
    simp only
    rw [h_step_2682 s hs, h_step_38128, h_step_6128, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = placeFinrankComplexDef K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have h_step_21489 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, h_step_21489, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [h_step_4308, h_step_49272]
    by_cases hA : A = ∅
    · simp only [auxDef_348, hA, ite_true, hρ, h_step_37963]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_step_27583]
      ring
    · simp [auxDef_348, hA]
  · simp only
    rw [h_step_37320, h_step_6128]
    by_cases hA : A = ∅
    · simp only [auxDef_348, hA, ite_true, hρ, h_step_37963]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_step_27583]
      ring
    · simp [auxDef_348, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have h_step_32698 : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have aux_sym_4200 : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_step_32698 hx)
    have h_step_2949 : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_step_2949 (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := norm_mem_lem M' h_step_42814 (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact norm_sum_le_of_place_lem_2 M' ŵ B h_step_26669 A s hs hsum

end aux_sym_9369

end AuxNs288
