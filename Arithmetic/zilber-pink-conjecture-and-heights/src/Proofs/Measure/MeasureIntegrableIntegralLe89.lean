module

public import Proofs.Metric.DistNnrealFinsetEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem indicator_sum_le_lem {k : ℕ} (D : AuxStruct29 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a + 2 * R * aux_sym_61 P (D.aux_sym_228.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734
  · rw [Set.indicator_of_mem ha]
    have h := sum_le_lem_47 P (D.aux_sym_228.deg a) u hq (2 * R)
    push_cast at h
    have hr := aux_le_lem_4423 (D.aux_sym_228.step a)
    have aux_sym_5010 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have h_step_26621 := aux_lem_29087 P (D.aux_sym_228.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.aux_sym_5734 : ℝ)) with h1 | h1
      · rw [aux_eq_lem_8242 D h1]
        exact Finset.sum_eq_zero fun i _ => aux_eq_zero_lem_1446 P _ _
      · have h2 : (D.aux_sym_5734 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [aux_eq_lem_16571 D h2]
        exact Finset.sum_eq_zero fun i _ => aux_eq_zero_lem_43 P _ _
    rw [hsum]
    positivity

theorem integral_le_lem_25 {k : ℕ} (D : AuxStruct29 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.aux_sym_5734 + 2 * R * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q) / q := by
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => measure_integrable_lem_2 P D.aux_sym_228 _ _
  have h_step_7201 : Integrable ((Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a :=
    h_step_7201.const_mul _
  have h_step_26621 : Integrable fun a : ℝ => 2 * (R : ℝ) * aux_sym_61 P (D.aux_sym_228.step a) (u : ZMod P) q :=
    (measure_integrable_lem_4 P D.aux_sym_228 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.aux_sym_5734 + 2 * R * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.aux_sym_5734 : ℝ)) D.aux_sym_5734).indicator 1 a +
            2 * R * aux_sym_61 P (D.aux_sym_228.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add h_step_26621)
            fun a => indicator_sum_le_lem P D u hq R a
      _ = 4 * q ^ 2 * D.aux_sym_5734 + 2 * R * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q := by
          rw [integral_add hind h_step_26621, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.aux_sym_5734 := Nat.cast_nonneg _; linarith), aux_sym_83]
          ring
  have aux_sym_8036 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (f := fun i : Fin q =>
      ∫ a, iInfDef_5 P (D.aux_sym_228.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.aux_sym_5734 + 2 * R * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ aux_sym_2439.ne']
      exact hsum)
  exact ⟨i, hi⟩

end aux_sym_9833
