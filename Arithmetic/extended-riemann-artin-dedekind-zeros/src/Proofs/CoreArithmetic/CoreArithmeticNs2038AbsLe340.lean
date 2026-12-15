module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130SumMem452

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem abs_le_lem_340 (r : ℕ) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) : IsCoreArithmeticLtPred46 r g l j k ≤ 1 := by
  unfold IsCoreArithmeticLtPred46
  split_ifs with hj
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      rw [div_le_one hr']
      have h1 := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
      have h2 : (0 : ℝ) ≤ (l : ℝ) + j := by positivity
      linarith
  · exact zero_le_one

theorem core_arithmetic_eq_lem_9058 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l : ℕ) (hl : l ≤ r) :
    IsCoreArithmeticLtPred46 r g l = coreArithmeticDef_1558 10 (coreArithmeticDef_464 (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r g l) (1 / 2)) (1 / 10)) := by
  have H := combinatorics_graph_eq_lem_646 r hr g l hl
  funext j k
  have h1 : 10 * coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r g l) (1 / 2) j k = IsCoreArithmeticLtPred46 r g l j k := congrFun (congrFun H j) k
  have hle := abs_le_lem_340 r g l j k
  have ha : coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r g l) (1 / 2) j k ≤ 1 / 10 := by
    rw [le_div_iff₀ (by norm_num), mul_comm, h1]; exact hle
  show IsCoreArithmeticLtPred46 r g l j k = 10 * min (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r g l) (1 / 2) j k) (1 / 10)
  rw [min_eq_left ha, h1]

theorem core_arithmetic_eq_lem_11812 (r : ℕ) (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) :
    primePrimeDef_36 r η k₀ i = coreArithmeticDef_1558 10 (coreArithmeticDef_464 (coreArithmeticDef_1558 (1 / 2) (IsLogLePred52 r η k₀ i)) (1 / 10)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  funext j k
  show primePrimeDef_36 r η k₀ i j k = 10 * min ((1 / 2) * IsLogLePred52 r η k₀ i j k) (1 / 10)
  unfold primePrimeDef_36 IsLogLePred52 artinGaloisDef_26
  split_ifs with h1 h2 h3
  · have ht : ((r - (i + j) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r (i + j)
    have h5 : ((r - (i + j) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r (i + j)
    have h_lt_hyp_532 : (0 : ℝ≥0) < 5 * r := mul_pos (by norm_num) (Nat.cast_pos.mpr hr)
    have core_arithmetic_eq_lem_23628 : ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r) ≤ 1 / 5 := by
      rw [div_le_iff₀ h_lt_hyp_532, ← mul_assoc, show (1 / 5 : ℝ≥0) * 5 = 1 by norm_num, one_mul]
      exact h5
    have hle : (1 / 2 : ℝ≥0) * (((r - (i + j) : ℕ) : ℝ≥0) / (5 * r)) ≤ 1 / 10 := by
      calc (1 / 2 : ℝ≥0) * (((r - (i + j) : ℕ) : ℝ≥0) / (5 * r)) ≤ 1 / 2 * (1 / 5) :=
            mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 zero_le
        _ = 1 / 10 := by norm_num
    rw [min_eq_left hle]
    apply NNReal.eq
    rw [Real.coe_toNNReal']
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_one]
    rcases le_or_gt (i + j) r with hν | hν
    · rw [Nat.cast_sub hν, Nat.cast_add]
      have hnn : 0 ≤ 1 - ((i : ℝ) + j) / r := by
        rw [sub_nonneg, div_le_one hr0]; exact_mod_cast hν
      rw [max_eq_left hnn]
      have e : (r : ℝ) / r = 1 := div_self hr0.ne'
      linear_combination (-1 : ℝ) * e
    · rw [Nat.sub_eq_zero_of_le hν.le]
      have hneg : 1 - ((i : ℝ) + j) / r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hr0, one_mul]; exact_mod_cast hν.le
      rw [max_eq_right hneg]
      simp
  · have h_step_hyp_48100 : (1 / 10 : ℝ≥0) ≤ 1 / 2 * 1 := by rw [← NNReal.coe_le_coe]; norm_num
    rw [min_eq_right h_step_hyp_48100, ← NNReal.coe_inj]
    norm_num
  · simp
  · simp

theorem core_arithmetic_eq_lem_9910 (c θ : ℝ≥0) (P : AbelianHeightsNs136) (h η : ℝ) :
    (coreArithmeticDef_1558 c (coreArithmeticDef_464 P θ)).convex_measure_eq_lem_2594 h η = fun j μ => c * min (P.convex_measure_eq_lem_2594 h η j μ) θ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_1558, coreArithmeticDef_464]
  split_ifs <;> simp

theorem core_arithmetic_eq_lem_23444 (c : ℝ≥0) (P : AbelianHeightsNs136) (h η : ℝ) :
    (coreArithmeticDef_1558 c P).convex_measure_eq_lem_2594 h η = fun j μ => c * P.convex_measure_eq_lem_2594 h η j μ := by
  funext j μ
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_1558]
  split_ifs <;> simp

theorem core_arithmetic_le_lem_4706 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) :
    (IsCoreArithmeticLtPred46 r g l j k : ℝ) ≤ r * ((IsCoreArithmeticLtPred46 r g l j k : ℝ) - IsCoreArithmeticLtPred46 r g l (j + 1) k) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ i : ℕ, (IsCoreArithmeticLtPred46 r g l i k : ℝ) =
      if i < g k then max (((r : ℝ) - ((l : ℝ) + i) - max 0 ((l : ℝ) + i + 1 - g k)) / r) 0 else 0 := by
    intro i; unfold IsCoreArithmeticLtPred46; split_ifs <;> simp [Real.coe_toNNReal']
  set X : ℝ := (r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k) with hX
  have h_log_le_hyp_1170 : X ≤ r := by
    have := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
    have : (0 : ℝ) ≤ (l : ℝ) + j := by positivity
    linarith
  have hnext : (r : ℝ) - ((l : ℝ) + ((j + 1 : ℕ) : ℝ)) - max 0 ((l : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 - g k) ≤ X - 1 := by
    have : max 0 ((l : ℝ) + j + 1 - g k) ≤ max 0 ((l : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 - g k) :=
      max_le_max le_rfl (by push_cast; linarith)
    push_cast at this ⊢
    linarith
  have hint : X ≤ 0 ∨ 1 ≤ X := by
    have hz : X = (((r : ℤ) - (l + j) - max 0 ((l : ℤ) + j + 1 - (g k : ℤ)) : ℤ) : ℝ) := by
      rw [hX]; first | (push_cast; ring) | push_cast
    obtain ⟨z, hz'⟩ : ∃ z : ℤ, z = (r : ℤ) - (l + j) - max 0 ((l : ℤ) + j + 1 - (g k : ℤ)) := ⟨_, rfl⟩
    rw [← hz'] at hz
    rw [hz]
    rcases le_or_gt z 0 with h | h
    · left; exact_mod_cast h
    · right
      have h1 : (1 : ℤ) ≤ z := by omega
      exact_mod_cast h1
  have hA := key j
  have hB := key (j + 1)
  rw [← hX] at hA
  set a := (IsCoreArithmeticLtPred46 r g l j k : ℝ)
  set b := (IsCoreArithmeticLtPred46 r g l (j + 1) k : ℝ)
  have polynomial_rings_eq_lem_496 : 0 ≤ b := NNReal.coe_nonneg _
  have h_le_hyp_12828 : b ≤ max ((X - 1) / r) 0 := by
    rw [hB]
    split_ifs
    · exact max_le_max (div_le_div_of_nonneg_right hnext hr0.le) le_rfl
    · exact le_max_right _ _
  by_cases hj : j < g k
  · rw [if_pos hj] at hA
    rcases hint with h_step_hyp_61424 | hX1
    · have ha : a = 0 := by rw [hA]; exact max_eq_right (div_nonpos_of_nonpos_of_nonneg h_step_hyp_61424 hr0.le)
      have hb : b = 0 := le_antisymm (by
        have : max ((X - 1) / r) 0 = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le)
        linarith) polynomial_rings_eq_lem_496
      rw [ha, hb]; simp
    · have ha : a = X / r := by rw [hA]; exact max_eq_left (div_nonneg (by linarith) hr0.le)
      have hb : b ≤ (X - 1) / r := by
        have : max ((X - 1) / r) 0 = (X - 1) / r := max_eq_left (div_nonneg (by linarith) hr0.le)
        linarith
      have h1 : (r : ℝ) * (X / r - (X - 1) / r) = 1 := by
        rw [← sub_div, sub_sub_cancel, mul_one_div_cancel hr0.ne']
      have h2 : X / r ≤ 1 := by rw [div_le_one hr0]; exact h_log_le_hyp_1170
      have h3 : (r : ℝ) * (X / r - (X - 1) / r) ≤ r * (a - b) := by
        apply mul_le_mul_of_nonneg_left _ hr0.le; linarith
      linarith
  · have hj' : ¬ j + 1 < g k := by omega
    rw [if_neg hj] at hA
    rw [hB, if_neg hj', hA]; simp

theorem core_arithmetic_le_of_exp_lem_34 (r : ℕ) {η : ℝ} (hη : 0 < η) (k₀ : ℤ) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l j : ℕ) (k : ℤ) :
    IsCoreArithmeticLtPred46 r g l j k ≤ primePrimeDef_36 r η k₀ l j k := by
  by_cases hj : j < g k
  · have hg0 : g k ≠ 0 := by omega
    obtain ⟨h1, h2⟩ := hg k hg0
    have core_arithmetic_exists_lem_758 : 0 ≤ k := by
      by_contra hneg
      push_neg at hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk hη.le
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.mpr this
      norm_num at h1
      linarith
    have schemes_curves_mem_lem_272 : k < ⌈Real.log 2 / η⌉ := by
      have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        norm_num at h2
        linarith
      have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; linarith
      have h5 : Real.log 2 / η ≤ ⌈Real.log 2 / η⌉ := Int.le_ceil _
      have : (k : ℝ) < ⌈Real.log 2 / η⌉ := by linarith
      exact_mod_cast this
    unfold IsCoreArithmeticLtPred46 primePrimeDef_36 artinGaloisDef_26
    rw [if_pos hj, if_pos ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩]
    apply Real.toNNReal_le_toNNReal
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [div_le_iff₀ hr0, sub_mul, div_mul_cancel₀ _ hr0.ne', one_mul]
      have := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
      linarith
  · unfold IsCoreArithmeticLtPred46
    rw [if_neg hj]
    exact zero_le

theorem core_arithmetic_eq_zero_of_exp_lem_2 (r : ℕ) {η : ℝ} (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l j : ℕ) (k : ℤ)
    (hk : ¬ IsExpLePred24 η k) : IsCoreArithmeticLtPred46 r g l j k = 0 := by
  unfold IsCoreArithmeticLtPred46
  split_ifs with hj
  · exfalso
    apply hk
    obtain ⟨h1, h2⟩ := hg k (by omega)
    norm_num at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rfl

theorem core_arithmetic_eq_lem_24552 (r : ℕ) (hr : 1 ≤ r) (g : ℤ → ℕ) (l j : ℕ) (k : ℤ) (hk : r ≤ g k) :
    IsCoreArithmeticLtPred46 r g l j k = artinGaloisDef_26 r l j k := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold IsCoreArithmeticLtPred46 artinGaloisDef_26
  split_ifs with hj
  · rcases le_or_gt (l + j + 1) (g k) with h | h
    · have h' : ((l : ℝ) + j + 1) ≤ g k := by exact_mod_cast h
      have hm : max (0 : ℝ) ((l : ℝ) + j + 1 - g k) = 0 := max_eq_left (by linarith)
      rw [hm, sub_zero, sub_div, div_self hr0.ne']
    · have h_step_hyp_26434 : r ≤ l + j := by omega
      have hlj : (r : ℝ) ≤ l + j :=   by exact_mod_cast h_step_hyp_26434
      have e1 : ((r : ℝ) - ((l : ℝ)   + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ hr0.le
        have := le_max_left (0 : ℝ)   ((l : ℝ) + j + 1 - g k)
        linarith
      have e2 : 1 - ((l : ℝ) + j) /   r ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀   hr0, one_mul]; exact hlj
      rw [Real.toNNReal_of_nonpos e1, Real.toNNReal_of_nonpos e2]
  · have h_step_hyp_26434 : r ≤ l + j := by omega
    have hlj : (r : ℝ) ≤ l + j :=   by exact_mod_cast h_step_hyp_26434
    have e2 : 1 - ((l : ℝ) + j) /   r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀   hr0, one_mul]; exact hlj
    rw [Real.toNNReal_of_nonpos e2]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
