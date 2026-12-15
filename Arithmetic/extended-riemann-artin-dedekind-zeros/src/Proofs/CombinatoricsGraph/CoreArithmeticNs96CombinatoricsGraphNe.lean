module

public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic1720
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CombinatoricsGraphLe
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasure686
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1024CombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96

open AnalyticZeroFree ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244 ArtinDedekindLSeries.CombinatoricsGraphNs1024

open Classical

theorem combinatorics_graph_ne_zero_lem_202 (η β : ℝ) (r h₀ : ℕ) (t : Fin (coreArithmeticDef_2400 β r h₀)) (k : ℤ) : coreArithmeticDef_484 η β r h₀ t k ≤ r :=
  combinatorics_graph_le_lem_1164 η β r h₀ _ k

theorem combinatorics_graph_prop_lem_904 {η β : ℝ} {r h₀ : ℕ} {x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : IsCardLePred124 η β r h₀ x k ≠ 0) : IsExpLePred8 1 η β k := by
  by_contra hI
  apply hk
  unfold IsCardLePred124
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [CoreArithmeticNs3006, hI]

private lemma log_le_lem_38 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem combinatorics_graph_prop_lem_780 {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    ConvexMeasureNs1968 η (coreArithmeticDef_484 η β r h₀) := by
  intro t k coeff_ne_zero_of_val_lem
  obtain ⟨hk, -, he, -⟩ := combinatorics_graph_le_lem_2658 one_pos hη (by linarith) (combinatorics_graph_prop_lem_904 (x := coreArithmeticDef_1258 β r h₀ t) coeff_ne_zero_of_val_lem)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem combinatorics_graph_le_lem_2106 {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (coreArithmeticDef_2400 β r h₀)) (k : ℤ) (hk : coreArithmeticDef_484 η β r h₀ t k ≠ 0) :
    0 ≤ k - logDef_48 η β ∧ (k - logDef_48 η β + 1) * η ≤ β₀ := by
  have hI := combinatorics_graph_prop_lem_904 (x := coreArithmeticDef_1258 β r h₀ t) hk
  simp only [IsExpLePred8, convexMeasureDef_756, polynomial_rings_eq_lem_5404, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have h_log_le_hyp_1096 : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have schemes_curves_mem_lem_272 : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have core_arithmetic_exists_lem_758 : Real.log (7 / 5 * (1 - β)) ≤ logDef_48 η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : logDef_48 η β ≤ k := by
    unfold logDef_48
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 h_log_le_hyp_1096)
  have diff_on_diff_exists_lem_8 := log_le_lem_38 hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem log_abs_le_lem_148 {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ logDef_48 η β := by
  unfold logDef_48
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem abs_le_lem_220 {η β : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(logDef_48 η β : ℝ) * η| ≤ 1 := by
  have h0 := log_abs_le_lem_148 hη hβ'
  have h_deriv_hyp_28 : (0 : ℝ) ≤ logDef_48 η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (logDef_48 η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma card_le_lem_258 (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma core_arithmetic_le_lem_4306 {η β : ℝ} {r h₀ : ℕ} (hN : CombinatoricsGraphNs 1 η β r 0) (x : Fin (convexMeasureDef_68 β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * convexMeasureDef_68 β r / 20) (core_arithmetic_eq_lem_15176 : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (IsCardLePred124 η β r h₀ x k : ℝ) := by
  have hβ := hN.val_fld_5168
  have hβ' := hN.prop_fld_1198
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ IsCardLePred124 η β r h₀ x k := by
    unfold IsCardLePred124
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have h_eq_hyp_9616 : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have IsSumExistsPred28 := convex_measure_le_of_exp_lem_14 (k := k) (l := (x.1 : ℕ)) (ν := ν) hN h_eq_hyp_9616 hl
      (by unfold convexMeasureDef_756; linarith) (by unfold polynomial_rings_eq_lem_5404 convexMeasureDef_756; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (IsCardLePred124 η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma sum_le_of_exp_lem_2 {η β : ℝ} {r h₀ : ℕ} (hN : CombinatoricsGraphNs 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (coreArithmeticDef_484 η β r h₀ t k : ℝ)) / coreArithmeticDef_2400 β r h₀ := by
  have hβ := hN.val_fld_5168
  have hβ' := hN.prop_fld_1198
  have hsum : ∑ t, (coreArithmeticDef_484 η β r h₀ t k : ℝ) = ∑ x, (IsCardLePred124 η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (coreArithmeticDef_1258 β r h₀) (fun x => (IsCardLePred124 η β r h₀ x k : ℝ))
  rw [hsum]
  set n := convexMeasureDef_68 β r with hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have h_step_hyp_61688 := card_le_lem_258 (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have h_eq_hyp_5226 := card_le_lem_258 (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at h_step_hyp_61688
  rw [← hB] at h_eq_hyp_5226
  push_cast at h_step_hyp_61688 h_eq_hyp_5226
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have h_le_hyp_8042 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (IsCardLePred124 η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact core_arithmetic_le_lem_4306 hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (IsCardLePred124 η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (IsCardLePred124 η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (IsCardLePred124 η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (coreArithmeticDef_2400 β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [coreArithmeticDef_2400]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem sum_le_lem_698 : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (logDef_48 η (coreArithmeticDef_1720 β₀)) (logDef_48 η (coreArithmeticDef_1720 β₀) + ⌈β₀ / η⌉),
      (∑ t, (coreArithmeticDef_484 η (coreArithmeticDef_1720 β₀) r h₀ t k : ℝ)) / coreArithmeticDef_2400 (coreArithmeticDef_1720 β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη val_fld_128 hr hh
  have hb1 : β₀ / 5 ≤ coreArithmeticDef_1720 β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * coreArithmeticDef_1720 β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold coreArithmeticDef_1720
    linarith
  have h_mem_hyp_4052 : coreArithmeticDef_1720 β₀ ≤ 1 / 500 := min_le_right _ _
  set β := coreArithmeticDef_1720 β₀ with h_step_hyp_31898
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have h_le_hyp_5230 : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : CombinatoricsGraphNs 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, h_le_hyp_5230, hr1, le_rfl⟩
  have h_log_height_hyp : 2 ≤ β * 2 ^ h₀ / 70 := by
    have core_arithmetic_eq_lem_23628 : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have h_le_hyp_15230 : x ≤ 1 / 10000 := by linarith
  set MatrixLinearNs2444 := Real.log (7 / 5 * (1 - x)) with h_le_hyp_5712
  set MatrixLinearNs380 := Real.log (7 / 5 * (1 + x)) with h_ne_zero_hyp_1758
  set h_eq_hyp_7516 := Real.log (7 / 5 * (1 - β)) with h_le_hyp_4022
  set linear_recurrence_eq_lem_486 : ℤ := ⌈MatrixLinearNs2444 / η⌉ with schemes_curves_mem_lem_272
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set linear_recurrence_eq_lem_476 := logDef_48 η β with core_arithmetic_exists_lem_758
  have h_step_hyp_22994 : MatrixLinearNs2444 + 3 * β / 40 ≤ MatrixLinearNs380 := by
    rw [h_le_hyp_5712, h_ne_zero_hyp_1758, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have matrix_linear_eq_lem_9940 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_le_hyp_11944 : MatrixLinearNs2444 ≤ h_eq_hyp_7516 + 2 * β := by
    rw [h_le_hyp_5712, h_le_hyp_4022, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have matrix_linear_eq_lem_9940 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h_le_hyp_2230 : MatrixLinearNs2444 ≤ linear_recurrence_eq_lem_486 * η := by
    have := Int.le_ceil (MatrixLinearNs2444 / η)
    rwa [div_le_iff₀ hη] at this
  have h_lt_hyp_116 : (linear_recurrence_eq_lem_486 : ℝ) * η < MatrixLinearNs2444 + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (MatrixLinearNs2444 / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_le_hyp_13586 : h_eq_hyp_7516 ≤ linear_recurrence_eq_lem_476 * η := by
    have := Int.le_ceil (h_eq_hyp_7516 / η)
    rwa [div_le_iff₀ hη] at this
  have h_le_hyp_174 : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have h_le_hyp_5554 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have h_le_hyp_10448 : linear_recurrence_eq_lem_476 ≤ linear_recurrence_eq_lem_486 := by
    rw [core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272]
    unfold logDef_48
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have IsTensorLiouvillePropPred10 : linear_recurrence_eq_lem_486 + m ≤ linear_recurrence_eq_lem_476 + ⌈β₀ / η⌉ := by
    have core_arithmetic_eq_of_has_deriv_lem_2 : ((linear_recurrence_eq_lem_486 + m - linear_recurrence_eq_lem_476 : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := core_arithmetic_eq_of_has_deriv_lem_2.trans (Int.le_ceil (β₀ / η))
    have : linear_recurrence_eq_lem_486 + m - linear_recurrence_eq_lem_476 ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_486 + m) ⊆ Finset.Ico linear_recurrence_eq_lem_476 (linear_recurrence_eq_lem_476 + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico h_le_hyp_10448 IsTensorLiouvillePropPred10
  have hT : ∀ k ∈ Finset.Ico linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_486 + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (coreArithmeticDef_484 η β r h₀ t k : ℝ)) / coreArithmeticDef_2400 β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h_le_hyp_5810 : (linear_recurrence_eq_lem_486 : ℝ) ≤ k := by exact_mod_cast hk.1
    have h_le_hyp_6162 : (k : ℝ) + 1 ≤ linear_recurrence_eq_lem_486 + m := by
      have : k + 1 ≤ linear_recurrence_eq_lem_486 + m := hk.2
      exact_mod_cast this
    refine sum_le_of_exp_lem_2 hN h_log_height_hyp ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right h_le_hyp_6162 hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show linear_recurrence_eq_lem_486 + (m : ℤ) - linear_recurrence_eq_lem_486 = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (coreArithmeticDef_484 η β r h₀ t k : ℝ)) / coreArithmeticDef_2400 β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_hyp_35472 := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem combinatorics_graph_le_lem_2876 {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ coreArithmeticDef_1720 β₀ ∧ 3 * coreArithmeticDef_1720 β₀ ≤ β₀ ∧ coreArithmeticDef_1720 β₀ ≤ 1 / 500 := by
  unfold coreArithmeticDef_1720
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96
