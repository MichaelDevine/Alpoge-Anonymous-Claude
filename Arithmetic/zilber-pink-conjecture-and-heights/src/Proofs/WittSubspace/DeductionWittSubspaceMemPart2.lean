import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.ConvexMeasure.DeductionSubmoduleEqInf
import Proofs.ConvexMeasure.DeductionInfPlaceLt
import Proofs.ZetaLSeries.DeductionZetaLseriesMem
import Proofs.WittSubspace.DeductionWittSubspaceEqPart7
import Proofs.WittSubspace.DeductionIdealNeZero
import Proofs.ConvexMeasure.DeductionMeasurable58

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma witt_subspace_mem_of_inf_place_ideal_lem (S : FractionalIdeal (𝓞 K)⁰ K) (W : K → ℂ) (B : ℝ)
    (hW : ∀ b, ‖W b‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : s.re = 3 / 2)
    (hsum : Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K} ↦ (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)))) :
    ‖absSumDef_20 (S : Set K) (fun b ↦ W b * infPlaceProdInfPlaceDef A b) s‖ ≤
      B * ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have matrix_linear_exists_lem_288 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K},
      ‖W a * infPlaceProdInfPlaceDef A a * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)‖ ≤
        B * (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro a
    have hpos : 0 < (|Algebra.norm ℚ (a : K)| : ℝ) := by
      have h1 := mixedEmbedding.fundamentalCone.norm_pos_of_mem a.2.2
      rw [mixedEmbedding.norm_eq_norm] at h1
      exact_mod_cast h1
    have h_step_hyp_63322 : ‖infPlaceProdInfPlaceDef A (a : K)‖ = 1 := by
      unfold infPlaceProdInfPlaceDef
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro v _
      unfold IsZetaLseriesLtPred
      split_ifs <;> simp
    rw [norm_mul, norm_mul, h_step_hyp_63322, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [neg_re, hs]
    exact mul_le_mul_of_nonneg_right (hW a) (by positivity)
  have h_eq_hyp_136 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) matrix_linear_exists_lem_288 (hsum.mul_left B)
  unfold absSumDef_20
  calc _ ≤ _ := norm_tsum_le_tsum_norm h_eq_hyp_136
    _ ≤ _ := h_eq_hyp_136.tsum_le_tsum matrix_linear_exists_lem_288 (hsum.mul_left B)
    _ = _ := tsum_mul_left

open scoped Classical in
theorem diff_lt_of_inf_place_ideal_lem (K : Type*) [Field K] [NumberField K] : ∃ ρ ρ' : ℂ,
    ∀ (Λ M : FractionalIdeal (𝓞 K)⁰ K) (A : Finset {v : InfinitePlace K // v.IsReal})
      (w : K → ℂ) (B : ℝ), Λ ≠ 0 → M ≠ 0 → M ≤ Λ →
      (∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) → (∀ a, ‖w a‖ ≤ B) →
      (∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = w a) →
      ∃ E Ê : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Ê ∧
        (∀ s : ℂ, 1 < s.re →
          E s = s * (s - 1) * cardInfPlaceDef_2 A s * absSumDef_20 (Λ : Set K) (fun a ↦ w a * infPlaceProdInfPlaceDef A a) s) ∧
        (∀ s : ℂ, 1 < s.re →
          Ê s = s * (s - 1) * cardInfPlaceDef_2 A s * absSumDef_20 (matrix_linear_eq_lem_88 (M : Set K))
            (fun b ↦ infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * infPlaceProdInfPlaceDef A b) s) ∧
        (∃ u : ℂ, u ^ 4 = 1 ∧ (A = ∅ → u = 1) ∧ ∀ s : ℂ,
          E s = u / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê (1 - s)) ∧
        E 0 = (if A = ∅ then ρ * w 0 else 0) ∧
        Ê 0 = (if A = ∅ then ρ' * infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w 0 else 0) ∧
        (∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → ‖absSumDef_20 (matrix_linear_eq_lem_88 (M : Set K))
            (fun b ↦ infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w b * infPlaceProdInfPlaceDef A b) s‖ ≤ C) := by
  classical
  set ρ : ℂ := (((2 : ℝ) ^ (NumberField.Units.rank K + 1) *
    (MeasureTheory.volume (infPlaceDef_4 K)).toReal : ℝ) : ℂ) with hρ
  refine ⟨ρ, ρ, ?_⟩
  intro Λ M A w B hΛ hM h_le_hyp_2354 hper hw hunit
  obtain ⟨M', h_ne_zero_hyp_1564, hM'⟩ := ideal_ne_zero_lem_28 M hM
  set ŵ := infPlaceCardSumDef (Λ : Submodule (𝓞 K) K).toAddSubgroup
    (M : Submodule (𝓞 K) K).toAddSubgroup w with h_step_hyp_31260
  have h_norm_le_hyp_92 : ∀ b, ‖ŵ b‖ ≤ B := submodule_norm_le_of_ideal_lem Λ M w B hw
  have h_step_hyp_27204 : ∀ (ε : (𝓞 K)ˣ), ∀ b ∈ M', ŵ ((ε : K) * b) * infPlaceProdInfPlaceDef A ((ε : 𝓞 K) : K) = ŵ b := by
    intro ε b hb
    have hb' : b ∈ matrix_linear_eq_lem_88 (M : Set K) := by rw [← hM']; exact hb
    exact submodule_eq_of_inf_place_ideal_lem_2 Λ M hM h_le_hyp_2354 A w hper hunit ε b hb'
  obtain ⟨P, hPf, h_tot_deg_le_hyp_60, h_mem_hyp_1110, hPε, h_step_hyp_55640, h_step_hyp_6996⟩ :=
    submodule_eq_of_inf_place_ideal_lem Λ M hΛ hM h_le_hyp_2354 A w B hper hw hunit
  have hn : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hn' : (Module.finrank ℚ K : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have artin_galois_eq_lem_6832 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-c * t) := by
    rw [hPf, h_step_hyp_55640]; exact exp_norm_le_of_inf_place_ideal_lem Λ hΛ w B hw A
  have matrix_linear_eq_lem_5466 : ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-c * t) := by
    rw [h_tot_deg_le_hyp_60, h_step_hyp_6996, ← hM']; exact exp_norm_le_of_inf_place_ideal_lem M' h_ne_zero_hyp_1564 ŵ B h_norm_le_hyp_92 A
  have hk : P.k = (Module.finrank ℚ K : ℕ) / 2 + (A.card : ℕ) := by
    rw [h_mem_hyp_1110]; simp [infPlaceFinrankCardDef_2]
  have h0 : A.card ≠ 0 → P.f₀ = 0 ∧ P.g₀ = 0 := by
    intro hA
    have hA' : A ≠ ∅ := fun h ↦ hA (by simp [h])
    rw [h_step_hyp_55640, h_step_hyp_6996]; simp [polynomialRingsDef_56, hA']
  obtain ⟨E, Ê, hE, h_step_hyp_59994, h_step_hyp_53932, h_step_hyp_3102, hFE, h_step_hyp_4904, h_eq_hyp_6486, C, hC⟩ :=
    ConvexMeasureNs38.diff_exp_norm_exists_lem P (Module.finrank ℚ K) hn A.card hk h0 artin_galois_eq_lem_6832 matrix_linear_eq_lem_5466
  set C1 : ℂ := ((Module.finrank ℚ K * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) with h_step_hyp_42976
  have val_fld_5610 : C1 ≠ 0 := by
    rw [h_step_hyp_42976]; exact_mod_cast (by positivity : (0 : ℝ) < Module.finrank ℚ K * 2 ^ NumberField.Units.rank K).ne'
  refine ⟨fun s ↦ C1 * E s, fun s ↦ C1 * Ê s, hE.const_mul _, h_step_hyp_59994.const_mul _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨-, hm⟩ := finrank_eq_of_inf_place_ideal_lem Λ hΛ w B hw A (fun ε a _ ↦ hunit ε a) s hs
    simp only
    rw [h_step_hyp_53932 s hs, hPf, h_step_hyp_55640]
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = infPlaceFinrankCardDef K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · intro s hs
    obtain ⟨-, hm⟩ := finrank_eq_of_inf_place_ideal_lem M' h_ne_zero_hyp_1564 ŵ B h_norm_le_hyp_92 A h_step_hyp_27204 s hs
    simp only
    rw [h_step_hyp_3102 s hs, h_tot_deg_le_hyp_60, h_step_hyp_6996, ← hM']
    have : ((Module.finrank ℚ K : ℕ) : ℂ) * s / 2 + ((A.card : ℕ) : ℂ) / 2 = infPlaceFinrankCardDef K A s := rfl
    rw [this, hm]
    have h2 : ((↑(Module.finrank ℚ K) * 2 ^ NumberField.Units.rank K : ℝ) : ℂ) = C1 := rfl
    rw [h2]
    field_simp
  · refine ⟨(-I) ^ A.card, ?_, ?_, ?_⟩
    · have h_eq_hyp_3792 : (-I : ℂ) ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
      rw [← pow_mul, mul_comm, pow_mul, h_eq_hyp_3792, one_pow]
    · intro hA; simp [hA]
    · intro s
      simp only
      rw [hFE s, hPε]
      ring
  · simp only
    rw [h_step_hyp_4904, h_step_hyp_55640]
    by_cases hA : A = ∅
    · simp only [polynomialRingsDef_56, hA, ite_true, hρ, h_step_hyp_42976]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_step_hyp_31260]
      ring
    · simp [polynomialRingsDef_56, hA]
  · simp only
    rw [h_eq_hyp_6486, h_step_hyp_6996]
    by_cases hA : A = ∅
    · simp only [polynomialRingsDef_56, hA, ite_true, hρ, h_step_hyp_42976]
      push_cast
      field_simp [hn']
      rw [pow_succ]
      try rw [h_step_hyp_31260]
      ring
    · simp [polynomialRingsDef_56, hA]
  · refine ⟨(‖C1‖ + 1) * (|C| + 1), fun s ↦ ?_⟩
    have h1 := hC s
    have hx : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := by positivity
    have h_le_hyp_9172 : C ≤ (‖C1‖ + 1) * (|C| + 1) := by
      nlinarith [le_abs_self C, norm_nonneg C1, abs_nonneg C]
    have matrix_linear_eq_lem_5150 : Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤
        Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_le_hyp_9172 hx)
    have h_le_hyp_810 : ‖E s‖ ≤ |C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    calc ‖C1 * E s‖ = ‖C1‖ * ‖E s‖ := norm_mul _ _
      _ ≤ ‖C1‖ * (|C| * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h_le_hyp_810 (norm_nonneg _)
      _ ≤ (‖C1‖ + 1) * ((|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ))) := by
          gcongr <;> linarith [norm_nonneg C1, abs_nonneg C]
      _ = (‖C1‖ + 1) * (|C| + 1) * Real.exp ((‖C1‖ + 1) * (|C| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
  · have hsum := abs_mem_of_ideal_lem M' h_ne_zero_hyp_1564 (3 / 2) (by norm_num)
    refine ⟨B * ∑' a : {x : K // x ∈ (M' : Set K) ∧ mixedEmbedding K x ∈
        mixedEmbedding.fundamentalCone K}, (|Algebra.norm ℚ (a : K)| : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
    intro s hs
    rw [← hM']
    exact witt_subspace_mem_of_inf_place_ideal_lem M' ŵ B h_norm_le_hyp_92 A s hs hsum

end ZetaLSeriesNs44

end Deduction
