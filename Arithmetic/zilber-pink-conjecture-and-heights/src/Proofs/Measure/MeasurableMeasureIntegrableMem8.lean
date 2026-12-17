module
public import Proofs.Measure.MeasureIntegralExpLt
public import Proofs.Measure.MeasurableMeasureContinuous2
public import Proofs.Finset.FinsetSum30
public import Proofs.Measure.MeasureZmodNnreal37

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6876
open aux_sym_9833

theorem aux_lem_25085 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold logDef_107
  split_ifs
  · exact aux_mem_lem_1682 (aux_lem_4548 (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem aux_eq_zero_lem_1538 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) h₀) * h₀) ≤ μ) :
    logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold logDef_107
  simp only [hμ0, ↓reduceIte]
  apply aux_eq_zero_lem_1594 (aux_lem_4548 (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + auxDef_1837 (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + auxDef_1837 (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (auxDef_1837 (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem integral_exp_le_lem_4 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + auxDef_1837 (1 / 20) h₀) * h₀) with ht
  have aux_sym_9449 : 0 ≤ t := by positivity
  set φ := logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := aux_lem_25085 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, logDef_107, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (aux_eq_zero_lem_1538 hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [aux_sym_9449]

theorem measurable_lem_163 (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold logDef_107
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (finsetSumDef_141 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem nnreal_le_lem_11 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    AuxNs5949 1 (aux_sym_8013 fun μ => (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((aux_sym_8013 (fun μ => (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := aux_lem_25085 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [aux_sym_8013]
    split_ifs
    · exact (measurable_lem_163 ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [aux_sym_8013]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [aux_sym_8013]
  · intro n hn
    simp [aux_sym_8013, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [aux_sym_8013, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [aux_sym_8013]

theorem aux_eq_zero_lem_1828 (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold logDef_107 finsetSumDef_141
  simp

theorem aux_lem_29151 (w : AuxNs1686) (ω : AuxNs26) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
      (aux_decl_55 (2 ^ h) α (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have h_step_55675 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ =>
      (aux_decl_55 (2 ^ h) α (logDef_107 (fun x => (nnrealDef_204 (200 * ℓ) (nnrealDef_2 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [aux_eq_zero_lem_1828, aux_decl_55, aux_sym_8013, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_step_55675]
  intro X _
  exact (w.aux_lem_6942 ω hS 1 _).mono hB he

theorem nnreal_lem_16 {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((aux_sym_8013 (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => aux_sym_8013 fun μ => (aux_decl_55 (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [aux_sym_8013, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', aux_decl_55, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [aux_sym_8013, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end aux_sym_9833.AuxNs6876
