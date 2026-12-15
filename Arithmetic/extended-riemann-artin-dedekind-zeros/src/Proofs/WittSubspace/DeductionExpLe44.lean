import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionWittSubspaceMemPart2
import Proofs.WittSubspace.DeductionIdealNormSum
import Proofs.ZetaLSeries.DeductionNormEq96
import Proofs.WittSubspace.DeductionWittSubspaceEqPart2

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma exp_le_lem_44 {C M y : ℝ} (h_step_hyp_39844 : C ≤ M) (hM : 0 ≤ M) (hy : 0 ≤ y) :
    C * Real.exp (C * y) ≤ M * Real.exp (M * y) :=
  (mul_le_mul_of_nonneg_right h_step_hyp_39844 (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_step_hyp_39844 hy)) hM)

private lemma norm_abs_le_lem_56 (s : ℂ) : ‖s‖ ≤ 1 + ‖s‖ ^ (3 / 2 : ℝ) := by
  rcases le_total ‖s‖ 1 with h | h
  · have : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    linarith
  · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_one] at this
    linarith

private lemma exp_norm_le_lem_66 (a : ℂ) {β : ℝ} (hβ : 0 < β) (E : ℂ → ℂ) (C : ℝ)
    (hC : ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C' : ℝ, ∀ s : ℂ, ‖a * (β : ℂ) ^ s * E s‖ ≤ C' * Real.exp (C' * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set L := |Real.log β|
  set D := |C|
  refine ⟨‖a‖ * D * Real.exp L + L + D, fun s => ?_⟩
  set y := ‖s‖ ^ (3 / 2 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg (norm_nonneg _) _
  have hL : 0 ≤ L := abs_nonneg _
  have hD : 0 ≤ D := abs_nonneg _
  have h1 : ‖(β : ℂ) ^ s‖ ≤ Real.exp L * Real.exp (L * y) := by
    refine (log_exp_norm_le_lem hβ s).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := norm_abs_le_lem_56 s
    nlinarith
  have h2 : ‖E s‖ ≤ D * Real.exp (D * y) :=
    (hC s).trans (exp_le_lem_44 (le_abs_self C) hD hy)
  have h3 : ‖a * (β : ℂ) ^ s * E s‖ ≤ (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
    rw [norm_mul, norm_mul]
    calc ‖a‖ * ‖(β : ℂ) ^ s‖ * ‖E s‖
        ≤ ‖a‖ * (Real.exp L * Real.exp (L * y)) * (D * Real.exp (D * y)) := by gcongr
      _ = (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y) := by
        rw [add_mul, Real.exp_add]; ring
  refine h3.trans ?_
  have hP : 0 ≤ ‖a‖ * D * Real.exp L := by positivity
  calc (‖a‖ * D * Real.exp L) * Real.exp ((L + D) * y)
      ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((L + D) * y) := by
        gcongr; linarith
    _ ≤ (‖a‖ * D * Real.exp L + L + D) * Real.exp ((‖a‖ * D * Real.exp L + L + D) * y) := by
        gcongr; linarith

private lemma exp_norm_sum_le_lem_4 {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, ∃ C : ℝ, ∀ s : ℂ, ‖f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) :
    ∃ C : ℝ, ∀ s : ℂ, ‖∑ i ∈ t, f i s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun s => by simp⟩
  | insert j t hj ih =>
    obtain ⟨C1, h1⟩ := h j
    obtain ⟨ArtinGaloisNs674, h2⟩ := ih
    refine ⟨2 * (|C1| + |ArtinGaloisNs674|), fun s => ?_⟩
    have hy : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Finset.sum_insert hj]
    have e1 := (h1 s).trans (exp_le_lem_44 (C := C1) (M := |C1| + |ArtinGaloisNs674|)
      (by linarith [le_abs_self C1, abs_nonneg ArtinGaloisNs674]) (by positivity) hy)
    have e2 := (h2 s).trans (exp_le_lem_44 (C := ArtinGaloisNs674) (M := |C1| + |ArtinGaloisNs674|)
      (by linarith [le_abs_self ArtinGaloisNs674, abs_nonneg C1]) (by positivity) hy)
    refine (norm_add_le _ _).trans ?_
    have hM : 0 ≤ |C1| + |ArtinGaloisNs674| := by positivity
    calc _ ≤ (|C1| + |ArtinGaloisNs674|) * Real.exp ((|C1| + |ArtinGaloisNs674|) * ‖s‖ ^ (3 / 2 : ℝ)) +
          (|C1| + |ArtinGaloisNs674|) * Real.exp ((|C1| + |ArtinGaloisNs674|) * ‖s‖ ^ (3 / 2 : ℝ)) := add_le_add e1 e2
      _ = (2 * (|C1| + |ArtinGaloisNs674|)) * Real.exp ((|C1| + |ArtinGaloisNs674|) * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (2 * (|C1| + |ArtinGaloisNs674|)) * Real.exp ((2 * (|C1| + |ArtinGaloisNs674|)) * ‖s‖ ^ (3 / 2 : ℝ)) := by
        gcongr; linarith

private lemma norm_abs_le_lem_32 (a k : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∀ s : ℂ, E s = k * Ê (1 - s))
    (h_step_hyp_59994 : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖)
    (s : ℂ) (hs : s.re = -1 / 2) :
    ‖a * (β : ℂ) ^ s * E s‖ ≤
      (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  have h1 : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
  rw [hfe s, h_step_hyp_59994 (1 - s) (by rw [h1]; norm_num)]
  have hb : ‖(β : ℂ) ^ s‖ = β ^ (-1 / 2 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hβ, hs]
  have e1 : ‖(1 : ℂ) - s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
  have e2 : ‖(1 : ℂ) - s - 1‖ ≤ 1 + ‖s‖ := by
    rw [show (1 : ℂ) - s - 1 = -s by ring, norm_neg]; linarith
  have matrix_linear_eq_lem_9940 := hG s hs
  have matrix_linear_eq_lem_662 : ‖Z (1 - s)‖ ≤ |D| := (hD _ h1).trans (le_abs_self D)
  simp only [norm_mul, hb]
  calc ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * (‖(1 : ℂ) - s‖ * ‖(1 : ℂ) - s - 1‖ * ‖G (1 - s)‖ * ‖Z (1 - s)‖))
      ≤ ‖a‖ * β ^ (-1 / 2 : ℝ) * (‖k‖ * ((1 + ‖s‖) * (1 + ‖s‖) * ((1 + ‖s‖) ^ n * ‖G s‖) * |D|)) := by
        gcongr
    _ = (‖a‖ * β ^ (-1 / 2 : ℝ) * ‖k‖ * |D|) * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by ring

private lemma norm_le_lem_1116 (a : ℂ) {β : ℝ} (hβ : 0 < β) (E Ê G Z : ℂ → ℂ) (D : ℝ) (n : ℕ)
    (hfe : ∃ k : ℂ, ∀ s : ℂ, E s = k * Ê (1 - s))
    (h_step_hyp_59994 : ∀ s : ℂ, 1 < s.re → Ê s = s * (s - 1) * G s * Z s)
    (hD : ∀ s : ℂ, s.re = 3 / 2 → ‖Z s‖ ≤ D)
    (hG : ∀ s : ℂ, s.re = -1 / 2 → ‖G (1 - s)‖ ≤ (1 + ‖s‖) ^ n * ‖G s‖) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = -1 / 2 →
      ‖a * (β : ℂ) ^ s * E s‖ ≤ C * (1 + ‖s‖) ^ (n + 2) * ‖G s‖ := by
  obtain ⟨k, hk⟩ := hfe
  exact ⟨_, norm_abs_le_lem_32 a k hβ E Ê G Z D n hk h_step_hyp_59994 hD hG⟩

private lemma diff_prop_lem_20 (a : ℂ) {β : ℝ} (hβ : 0 < β) {E : ℂ → ℂ}
    (hE : Differentiable ℂ E) : Differentiable ℂ (fun s : ℂ => a * (β : ℂ) ^ s * E s) :=
  ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 hβ.ne'))).const_mul a).mul hE

theorem diff_exp_norm_exists_lem (c : ZetaLSeriesNs6 K) : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.cardDef_4 s * c.lseriesCoeffDef s) ∧
    (¬ c.IdealSuppSchemeStruct → ξ 1 = 0 ∧ ξ 0 = 0) ∧
    (c.inf_place_fld.Nonempty → ξ 0 = 0) ∧
    (∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ s : ℂ, s.re = -1 / 2 → ‖ξ s‖ ≤ C * (1 + ‖s‖) ^ N * ‖c.cardDef_4 s‖) := by
  classical
  obtain ⟨n, Λ, M, w, a, β, B, h_step_hyp_17138, hL, h0, h1⟩ := ideal_norm_sum_exists_lem c
  obtain ⟨ρ, ρ', hP⟩ := diff_lt_of_inf_place_ideal_lem K
  have hP' := fun i => hP (Λ i) (M i) c.inf_place_fld (w i) B (h_step_hyp_17138 i).1 (h_step_hyp_17138 i).2.1 (h_step_hyp_17138 i).2.2.1
    (h_step_hyp_17138 i).2.2.2.1 (h_step_hyp_17138 i).2.2.2.2.1 (h_step_hyp_17138 i).2.2.2.2.2.1
  choose E Ê hE h_step_hyp_59994 h_step_hyp_48128 h_step_hyp_51600 h_prod_mem_hyp_4 using hP'
  choose u h_lt_hyp_562 hu1 hfe using fun i => (h_prod_mem_hyp_4 i).1
  have h_step_hyp_4904 := fun i => (h_prod_mem_hyp_4 i).2.1
  have h_eq_hyp_6486 := fun i => (h_prod_mem_hyp_4 i).2.2.1
  choose polynomialRingsDef_178 hCE using fun i => (h_prod_mem_hyp_4 i).2.2.2.1
  choose MatrixLinearNs1104 hCD using fun i => (h_prod_mem_hyp_4 i).2.2.2.2
  have hβ : ∀ i, 0 < β i := fun i => (h_step_hyp_17138 i).2.2.2.2.2.2
  have hg : ∀ s, c.cardDef_4 s = cardInfPlaceDef_2 c.inf_place_fld s := fun s => rfl
  refine ⟨fun s => ∑ i, a i * (β i : ℂ) ^ s * E i s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum (fun i _ => diff_prop_lem_20 (a i) (hβ i) (hE i))
  · intro s hs
    simp only [hL s hs, hg, Finset.mul_sum, h_step_hyp_48128 _ s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro hc
    by_cases hA : c.inf_place_fld = ∅
    · refine ⟨?_, ?_⟩
      · have key : ∀ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 =
            (ρ' / ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (a i * (β i : ℂ) *
              infPlaceCardSumDef (Λ i : Submodule (𝓞 K) K).toAddSubgroup
                (M i : Submodule (𝓞 K) K).toAddSubgroup (w i) 0 /
              ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) := by
          intro i
          rw [hfe i 1, sub_self, h_eq_hyp_6486 i, ite_eq_left hA, hu1 i hA, cpow_one]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h1 hA hc, mul_zero]
      · have key : ∀ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = ρ * (a i * w i 0) := by
          intro i
          rw [h_step_hyp_4904 i, ite_eq_left hA, cpow_zero]
          ring
        show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, h0 hA hc, mul_zero]
    · refine ⟨?_, ?_⟩
      · show ∑ i, a i * (β i : ℂ) ^ (1 : ℂ) * E i 1 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hfe i 1, sub_self, h_eq_hyp_6486 i, ite_eq_right hA]
        ring
      · show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h_step_hyp_4904 i, ite_eq_right hA]
        ring
  · intro coeff_ne_zero_of_val_lem
    have hA : c.inf_place_fld ≠ ∅ := coeff_ne_zero_of_val_lem.ne_empty
    show ∑ i, a i * (β i : ℂ) ^ (0 : ℂ) * E i 0 = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h_step_hyp_4904 i, ite_eq_right hA]
    ring
  · exact exp_norm_sum_le_lem_4 _ _ fun i => exp_norm_le_lem_66 (a i) (hβ i) (E i) (polynomialRingsDef_178 i) (hCE i)
  · choose ConvexMeasureGenNs h_step_hyp_9172 using fun i => norm_le_lem_1116 (a i) (hβ i) (E i) (Ê i) (cardInfPlaceDef_2 c.inf_place_fld) _ (MatrixLinearNs1104 i)
      (Module.finrank ℚ K) ⟨_, hfe i⟩ (h_step_hyp_51600 i) (hCD i) (fun s hs => finrank_norm_le_of_inf_place_lem_4 _ hs)
    refine ⟨∑ i, ConvexMeasureGenNs i, Module.finrank ℚ K + 2, fun s hs => ?_⟩
    rw [hg, Finset.sum_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h_step_hyp_9172 i s hs)

end ZetaLSeriesNs44

end Deduction
