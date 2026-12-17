module

public import Proofs.Polynomial.PolyMatrix3
import Proofs.Measure.MeasurableMeasureIntegrableLe66
import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020 MeasureTheory

theorem MeasurePolyNs2.finset_sum_mem_lem_45 (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_eq_lem_12023 : F.E.aux_sym_5734 = k * F.aux_sym_7579 := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_5734, F.aux_sym_3438]

theorem aux_lem_26079 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) (a : ℝ) :
    ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step a =
      (F.E.aux_decl_973 ((2 * (F.E.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat)).map (aux_sym_8762 p _) := by
  rw [aux_sym_6440.aux_sym_3903, F.E.toAuxStruct29.aux_eq_lem_9223 hp]
  have h : F.E.toAuxStruct29.aux_sym_204 (a - (F.E.aux_sym_5734 : ℝ)) = (2 * (F.E.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [aux_sym_10033.AuxStruct29.aux_sym_204, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem aux_eq_lem_14661 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step a = ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step b := by
  rw [F.aux_lem_26079 hp, F.aux_lem_26079 hp, h]

theorem aux_eq_lem_6139 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.aux_lem_26079 hp, F.E.toAuxStruct29.aux_eq_lem_4543 hp (by omega)]

theorem aux_eq_zero_lem_918 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) {a : ℝ} (ha : 2 * (F.E.aux_sym_5734 : ℝ) < a) :
    val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step a) = 0 := by
  have hc : 2 * (F.E.aux_sym_5734 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.aux_sym_5734 : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.aux_lem_26079 hp, aux_sym_3844.aux_eq_lem_4150, F.E.toAuxStruct29.aux_eq_lem_6395 hp, h0]
  simp [aux_sym_10033.AuxStruct29.aux_sym_7793]

theorem aux_eq_lem_13173 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) {n : ℕ} (hn : n < 2 * F.E.aux_sym_5734) :
    val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step ((n : ℝ) + 1)) = F.E.aux_sym_7793 (2 * F.E.aux_sym_5734 - n) := by
  rw [F.aux_lem_26079 hp, aux_sym_3844.aux_eq_lem_4150, F.E.toAuxStruct29.aux_eq_lem_6395 hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem aux_le_lem_602 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) (e : ℕ) : 0 ≤ F.E.aux_sym_7793 e := by
  rw [← F.E.toAuxStruct29.aux_eq_lem_6395 hp e, ← aux_sym_3844.aux_eq_lem_4150]
  exact aux_sym_6440.aux_sym_10201 _

theorem aux_le_lem_5555 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) (e : ℕ) : F.E.aux_sym_7793 e ≤ 1 := by
  rw [← F.E.toAuxStruct29.aux_eq_lem_6395 hp e, ← aux_sym_3844.aux_eq_lem_4150, ← A.mass, ← aux_sym_3844.aux_sym_10508]
  exact aux_sym_6440.aux_sym_630 _

theorem sum_lem_173 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) :
    aux_sym_2804 ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) ^ 2 =
      ∑ n : Fin (k * (2 * F.aux_sym_7579)), (2 * (n : ℝ) + 1) * F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) := by
  have hN : k * (2 * F.aux_sym_7579) = 2 * F.E.aux_sym_5734 := by rw [F.aux_eq_lem_12023]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (aux_sym_6440.aux_sym_5520 (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.aux_sym_5734 + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h_step_25479 : ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).aux_decl_3 = μ := by
    refine aux_sym_6440.aux_eq_lem_9475 _ fun a => ?_
    have h_step_12338 : ∀ j ∈ Finset.range (2 * F.E.aux_sym_5734 + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (max a (j : ℝ))) -
            val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (max a ((j + 1 : ℕ) : ℝ)))) := by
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
          rw [max_eq_right aux_sym_4153, F.aux_eq_lem_14661 hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at aux_sym_4153
          rw [max_eq_left aux_sym_4153.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.aux_sym_5734 + 1),
        0 ≤ val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (max a (j : ℝ))) -
          val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (aux_sym_6440.aux_sym_5520 (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl h_step_12338,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_step_24092 := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734).step (max a (j : ℝ)))) (2 * F.E.aux_sym_5734 + 1)
    rw [h_step_24092, F.aux_eq_zero_lem_918 hp (a := max a ((2 * F.E.aux_sym_5734 + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.aux_eq_lem_6139 hp le_rfl, F.aux_eq_lem_6139 hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [aux_sym_6440.integral_eq_lem_94, h_step_25479, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [MeasurePolyNs2.finset_sum_mem_lem_45 V (2 * F.E.aux_sym_5734)]
  have hV0 : V (2 * F.E.aux_sym_5734 + 1) = 0 := by
    rw [hV]
    exact F.aux_eq_zero_lem_918 hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.aux_eq_lem_13173 hp hn]

theorem sum_le_lem_224 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) :
    ∑ n : Fin (k * (2 * F.aux_sym_7579)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) ≤
      aux_sym_2804 ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) ^ 2 / (2 * k) := by
  rw [F.sum_lem_173 hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.aux_le_lem_602 hp (k * (2 * F.aux_sym_7579) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ h_step_53081 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) / (2 * k) := by ring

theorem sum_le_lem_229 {p : ℚ × ℚ} (hp : F.E.aux_sym_10349 p) :
    aux_sym_2804 ((F.E.aux_sym_347 p).aux_sym_366 F.E.aux_sym_5734) ^ 2 / (2 * k) - 2 * k * (2 * F.aux_sym_7579 : ℕ) ≤
      ∑ n : Fin (k * (2 * F.aux_sym_7579)), ((n : ℝ) / k - 1) * F.E.aux_sym_7793 ((k * (2 * F.aux_sym_7579)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.sum_lem_173 hp]
  have hS : ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) ≤ (k : ℝ) * (2 * F.aux_sym_7579) := by
    calc ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)
        ≤ ∑ _n : Fin (k * (2 * F.aux_sym_7579)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.aux_le_lem_5555 hp _
      _ = (k : ℝ) * (2 * F.aux_sym_7579) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) :=
    Finset.sum_nonneg fun n _ => F.aux_le_lem_602 hp _
  have heq : ∑ n : Fin (k * (2 * F.aux_sym_7579)), ((n : ℝ) / k - 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) =
      (∑ n : Fin (k * (2 * F.aux_sym_7579)), (2 * (n : ℝ) + 1) * F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have h_step_10441 : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.aux_sym_7579)), F.E.aux_sym_7793 (k * (2 * F.aux_sym_7579) - n) :=
    mul_le_mul_of_nonneg_right h_step_10441 hS0
  have h_step_12408 : (0 : ℝ) ≤ (k : ℝ) * (2 * F.aux_sym_7579) := by positivity
  push_cast
  nlinarith

end AuxNs5834

end aux_sym_10207.aux_sym_4778

