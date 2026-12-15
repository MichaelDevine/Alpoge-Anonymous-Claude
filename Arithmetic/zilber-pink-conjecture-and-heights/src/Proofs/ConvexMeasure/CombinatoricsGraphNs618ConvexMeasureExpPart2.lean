module
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureNs466
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart28
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart17

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree

open ConvexMeasureNs1694 in
theorem convex_measure_prop_of_exp_lem {e : ℝ → ℝ} (he : ConvexMeasureNs466 (1 / 20) e) (g : CoreArithmeticNs2422) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (prop_fld_236 : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let h_step_hyp_43546 : ℝ → ℝ := IsLogLtPred2 e (1 / 20) h₀ β' 0 j₂
    let h_step_hyp_50574 : ℝ → ℝ := IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA artinGaloisDef_970 : ℕ → ℕ),
      (∀ α < A, iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) ∧ g.β * Real.exp (artinGaloisDef_970 α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (absDef_2 A α (h_step_hyp_50574 μ) - g.sumDef_520 (iA α) (artinGaloisDef_970 α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), h_step_hyp_50574 μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (artinGaloisDef_970 α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (absDef_2 A (A - 1 - α) (h_step_hyp_43546 μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → h_step_hyp_43546 μ = 0 := by
  intro h₀ β' j₂ j₃ h_step_hyp_43546 h_step_hyp_50574
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have h_eq_hyp_5498 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_eq_hyp_5498
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have h_step_hyp_36324 : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have prop_fld_1538 : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have h_lt_hyp_672 := g.val_fld_5168
  have h_mem_hyp_2110 := g.val_fld_6058
  have h_step_hyp_560 := g.prop_fld_1322
  have h_exp_le_hyp_66 : Real.exp g.η ≤ 10 / 9 := exp_le_lem_228 (by linarith)
  have hρ := convex_measure_le_lem_1418 hh
  have h_lt_hyp_894 : (0 : ℝ) ≤ (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_34626 : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos prop_fld_1538 hβ')]; field_simp
  have h_step_hyp_5936 : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have h_log_hyp_574 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have h_log_hyp_530 : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at h_log_hyp_574 h_log_hyp_530
  have h_eq_hyp_9294 : 15 / 16 ≤ Real.log (M / β') := by
    have h_norm_lt_hyp_22 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_norm_lt_hyp_22
    linarith
  have h_le_hyp_5712 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have h_dvd_hyp_98 : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ prop_fld_1538]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_dvd_hyp_98
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have val_fld_2332 : j₂ + (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) < j₃ - coreArithmeticDef_400 (1 / 20) h₀ := by
    have : ((j₂ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have h_le_hyp_12790 : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have h_step_hyp_49728 : ∀ s : ℤ, j₂ - (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + coreArithmeticDef_400 (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have h_eq_hyp_8490 : (j₂ : ℝ) - (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_eq_hyp_8490 hh.le
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at log_sum_prod_exists_lem
    exact exp_le_lem_312 hβ' h_step_hyp_34626 (by linarith) (by linarith)
  have h_step_hyp_47548 : ∀ s : ℤ, j₃ - (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + coreArithmeticDef_400 (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have h_eq_hyp_8490 : (j₃ : ℝ) - (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (coreArithmeticDef_400 (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_eq_hyp_8490 hh.le
    have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at log_sum_prod_exists_lem
    exact exp_le_lem_312 hβ' h_step_hyp_5936 (by linarith) (by linarith)
  have h_step_hyp_58856 : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + coreArithmeticDef_400 (1 / 20) h₀ ∧ j₃ - (coreArithmeticDef_400 (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + coreArithmeticDef_400 (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_step_hyp_50574 μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := exp_iff_lem_24 he hh hh' hβ' val_fld_2332 hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact h_step_hyp_49728 _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [core_arithmetic_eq_lem_15176]; exact h_step_hyp_47548 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_step_hyp_50574 μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, core_arithmetic_eq_lem_15176]; exact (hpq α hα).2.2.2.2 μ hμ
  have h_eq_zero_hyp_56 : ∀ α < A, β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [core_arithmetic_eq_lem_15176]; exact h_step_hyp_58856 _ _ (hpq α hα).2.2.1
  have h_mem_hyp_2256 : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have h_lt_hyp_156 : ∀ α < A, 0 < u α := fun α hα => by linarith [h_mem_hyp_2256 α hα]
  have h_lt_hyp_1372 : ∀ α < A, 0 < v α := fun α hα => by linarith [h_mem_hyp_2256 α hα, huv α hα]
  obtain ⟨iA, h_step_hyp_3272⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨artinGaloisDef_970, htA⟩ : ∃ artinGaloisDef_970 : ℕ → ℕ, ∀ α, artinGaloisDef_970 α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [h_step_hyp_3272]; exact log_exp_le_lem_124 h_lt_hyp_672 (h_mem_hyp_2256 α hα) h_mem_hyp_2110
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (artinGaloisDef_970 α * g.η) ∧
      g.β * Real.exp (artinGaloisDef_970 α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact log_exp_le_lem_124 h_lt_hyp_672 (le_trans (h_mem_hyp_2256 α hα) (huv α hα)) h_mem_hyp_2110
  have core_arithmetic_le_of_exp_norm_lem : ∀ α < A, iA α ≤ artinGaloisDef_970 α := fun α hα => by
    rw [h_step_hyp_3272, htA]; exact log_le_lem_1586 h_lt_hyp_672 (h_lt_hyp_156 α hα) (huv α hα) h_mem_hyp_2110
  have cardSumDef_10 : ∀ α < A, artinGaloisDef_970 α ≤ g.K := fun α hα => by
    rw [htA]; exact log_le_of_exp_lem_10 h_lt_hyp_672 (h_lt_hyp_1372 α hα) h_mem_hyp_2110 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, h_step_hyp_50574 μ ∈ Set.Icc 0 1 := convex_measure_mem_lem_324 he hh hh' j₂ j₃
  have h_not_hyp_46 : ∀ μ, 0 < μ → 0 < h_step_hyp_50574 μ → h_step_hyp_50574 μ < 1 →
      (β' * Real.exp (((j₂ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases schemesCurvesDef_22 he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have h_le_hyp_11618 := h_step_hyp_58856 (j₂ - coreArithmeticDef_400 (1 / 20) h₀) (j₂ + coreArithmeticDef_400 (1 / 20) h₀) (by omega)
  have h_le_hyp_7890 := h_step_hyp_58856 (j₃ - coreArithmeticDef_400 (1 / 20) h₀) (j₃ + coreArithmeticDef_400 (1 / 20) h₀) (by omega)
  have h_step_hyp_52586 : ∀ s : ℤ, Real.log (β' * Real.exp (((s + coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [log_exp_le_lem_58 hβ', log_exp_le_lem_58 hβ']
    push_cast
    linarith
  have h_step_hyp_17392 : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, artinGaloisDef_970, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have h_eq_hyp_340 : (0.8 : ℝ) = 4 / 5 := by norm_num
    have h_step_hyp_31906 : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [h_eq_hyp_340, h_step_hyp_31906]
    have h_exp_hyp_50 := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have h_exp_le_hyp_110 : 0 ≤ M * Real.exp g.η := by positivity
    have h_exp_le_hyp_134 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨core_arithmetic_le_of_exp_norm_lem α hα, cardSumDef_10 α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (convex_measure_prop_of_measurable_exp_lem_2 g (φ := h_step_hyp_50574) (measurable_prop_lem_50 _ _ _ _ _ _) hx h_not_hyp_46 hP₁ hP₂
      h_le_hyp_11618 h_le_hyp_7890 u v iA artinGaloisDef_970 hI h_lt_hyp_156 h_lt_hyp_1372 hU hV core_arithmetic_le_of_exp_norm_lem) ?_
    linarith [h_step_hyp_52586 j₂, h_step_hyp_52586 j₃]
  · refine exp_sum_integral_le_lem_2 g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v artinGaloisDef_970 hI
      (fun α hα => (hV α hα).1)
    · show IsLogLtPred2 e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [IsLogLtPred2, if_neg (not_lt.2 hμ)]
    · have h1 := exp_lt_lem_36 he hh hβ' j₂ j₃ hμ h0
      have h2 := (h_step_hyp_47548 (j₃ + coreArithmeticDef_400 (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (convex_measure_prop_of_measurable_exp_lem g (φ := h_step_hyp_50574) (ψ := h_step_hyp_43546) (measurable_prop_lem_50 _ _ _ _ _ _) hx
      h_not_hyp_46 hP₁ hP₂ h_le_hyp_11618 h_le_hyp_7890 u v iA hI h_lt_hyp_156 hU prop_fld_236 ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨convex_measure_eq_of_exp_lem_4 he hh hh' hβ' h_le_hyp_12790 hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (h_eq_zero_hyp_56 α hα)⟩
        have e1 : Real.exp (((coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          exp_le_lem_228 (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨convex_measure_eq_zero_of_exp_lem_4 he hh hβ' j₂ hμ0 (le_trans (h_step_hyp_58856 _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 h_exp_le_hyp_66 (Real.exp_pos _).le (by positivity)
        have h3 := (h_step_hyp_47548 (j₃ - coreArithmeticDef_400 (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [h_step_hyp_52586 j₂, h_step_hyp_52586 j₃]
  · intro μ hμ
    refine convex_measure_eq_zero_of_exp_lem_6 he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(coreArithmeticDef_400 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      exp_le_lem_434 (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end AnalyticZeroFree
