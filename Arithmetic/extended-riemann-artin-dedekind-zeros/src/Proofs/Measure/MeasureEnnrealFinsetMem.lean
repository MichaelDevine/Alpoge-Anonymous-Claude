module

public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs4377

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 aux_sym_10020 MeasureTheory

theorem finset_sum_mem_lem_53 (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem sum_le_lem_449 {A : aux_sym_279} {z : A.M.F} {R₀ : ℕ} (hz : aux_sym_10033.AuxNs2652 z R₀) (hf : A.AuxNs1526 z) :
    ∑ j : Fin (2 * R₀), ((2 * R₀ - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (z.step ((R₀ : ℝ) - j)) ≤
      1 / 2 * aux_sym_2804 (z.aux_sym_366 R₀) ^ 2 + R₀ := by
  have aux_sym_5024 : ∀ a : ℝ, (z.aux_sym_366 R₀).step a = z.step (((⌈a⌉ - R₀ : ℤ)) : ℝ) := fun a => by
    rw [aux_sym_6440.aux_sym_3903, hz.1, Int.ceil_sub_natCast]
  have heq : ∀ {a b : ℝ}, ⌈a⌉ = ⌈b⌉ → (z.aux_sym_366 R₀).step a = (z.aux_sym_366 R₀).step b := fun h => by
    rw [aux_sym_5024, aux_sym_5024, h]
  have h_step_4346 : ∀ {a : ℝ}, a ≤ 0 → val ((z.aux_sym_366 R₀).step a) = val (⊤ : A.M.Sub Unit) := fun {a} ha => by
    have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    have hle : (((⌈a⌉ - R₀ : ℤ)) : ℝ) ≤ -(R₀ : ℝ) := by
      have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc
      push_cast; linarith
    have h1 := z.anti hle
    rw [hz.2.1] at h1
    rw [aux_sym_5024, top_unique h1]
  have hlt : ∀ {a : ℝ}, 2 * (R₀ : ℝ) < a → val ((z.aux_sym_366 R₀).step a) = 0 := fun {a} ha => by
    have hc : 2 * (R₀ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
    have hle : (R₀ : ℝ) + 1 ≤ (((⌈a⌉ - R₀ : ℤ)) : ℝ) := by
      have : (2 * (R₀ : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := hc
      have h' : ((2 * (R₀ : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢; linarith
    have h1 := z.anti hle
    rw [hz.2.2] at h1
    rw [aux_sym_5024, le_bot_iff.1 h1]
    first | exact aux_sym_7861.val_bot | exact AuxStruct315.val_bot | simp [aux_sym_7861.val_bot]
  have h_step_22516 : ∀ a : ℝ, val ((z.aux_sym_366 R₀).step a) ≤ 1 := fun a => by
    rw [← A.mass, ← aux_sym_3844.aux_sym_10508]
    exact aux_sym_6440.aux_sym_630 _
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val ((z.aux_sym_366 R₀).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (aux_sym_6440.aux_sym_5520 ((z.aux_sym_366 R₀).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * R₀ + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h_step_25479 : (z.aux_sym_366 R₀).aux_decl_3 = μ := by
    refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
    have h_step_12338 : ∀ j ∈ Finset.range (2 * R₀ + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val ((z.aux_sym_366 R₀).step (max a (j : ℝ))) -
            val ((z.aux_sym_366 R₀).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases aux_sym_4153 : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right aux_sym_4153, heq (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at aux_sym_4153
          rw [max_eq_left aux_sym_4153.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * R₀ + 1),
        0 ≤ val ((z.aux_sym_366 R₀).step (max a (j : ℝ))) -
          val ((z.aux_sym_366 R₀).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (aux_sym_6440.aux_sym_5520 ((z.aux_sym_366 R₀).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl h_step_12338,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_step_24092 := Finset.sum_range_sub'
      (fun j : ℕ => val ((z.aux_sym_366 R₀).step (max a (j : ℝ)))) (2 * R₀ + 1)
    rw [h_step_24092, hlt (a := max a ((2 * R₀ + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, h_step_4346 le_rfl, h_step_4346 ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  have h_step_14260 : aux_sym_2804 (z.aux_sym_366 R₀) ^ 2 = ∑ n ∈ Finset.range (2 * R₀), (2 * (n : ℝ) + 1) * V (n + 1) := by
    rw [aux_sym_6440.integral_eq_lem_94, h_step_25479, hμ,
      integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
    rw [finset_sum_mem_lem_53 V (2 * R₀)]
    have hV0 : V (2 * R₀ + 1) = 0 := by
      rw [hV]
      exact hlt (by push_cast; linarith)
    rw [hV0, mul_zero, sub_zero]
  have hlhs : ∑ j : Fin (2 * R₀), ((2 * R₀ - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (z.step ((R₀ : ℝ) - j)) =
      ∑ n ∈ Finset.range (2 * R₀), ((n : ℝ) + 1) * V (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((2 * R₀ - j : ℕ) : ℝ) * aux_sym_3844.aux_sym_6360 (z.step ((R₀ : ℝ) - j))) (2 * R₀),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have e1 : 2 * R₀ - (2 * R₀ - 1 - n) = n + 1 := by omega
    rw [e1, hV]
    dsimp only
    rw [← aux_sym_3844.aux_eq_lem_4150, aux_sym_6440.aux_sym_3903]
    have e2 : (R₀ : ℝ) - ((2 * R₀ - 1 - n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - R₀ := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e2]
    push_cast
    ring
  have h_step_37384 : ∑ n ∈ Finset.range (2 * R₀), V (n + 1) ≤ 2 * R₀ := by
    calc ∑ n ∈ Finset.range (2 * R₀), V (n + 1) ≤ ∑ _n ∈ Finset.range (2 * R₀), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by rw [hV]; exact h_step_22516 _
      _ = 2 * R₀ := by simp
  have hsplit : ∑ n ∈ Finset.range (2 * R₀), ((n : ℝ) + 1) * V (n + 1) =
      1 / 2 * ∑ n ∈ Finset.range (2 * R₀), (2 * (n : ℝ) + 1) * V (n + 1) +
        1 / 2 * ∑ n ∈ Finset.range (2 * R₀), V (n + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hlhs, h_step_14260, hsplit]
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs4377
