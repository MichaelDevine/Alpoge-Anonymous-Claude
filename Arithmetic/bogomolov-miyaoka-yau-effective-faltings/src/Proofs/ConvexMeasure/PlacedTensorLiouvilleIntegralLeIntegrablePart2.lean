module

public import Proofs.MatrixLinear.PlacedTensorLiouvillePPMatrixLe164

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem integral_le_of_integrable_lem {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (matrixLinearDef_936 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => matrixLinearDef_936 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def primePrimeDef_28 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 K v) fun i => (y i).step (a - β i)

theorem convex_measure_lt_lem_248 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    IsMatrixCardMatrixLtPred v y β a = ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [IsMatrixCardMatrixLtPred, convex_measure_eq_of_matrix_lem_132, primePrimeDef_28]

theorem convex_measure_lt_lem_342 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (primePrimeDef_28 v y β) :=
  fun _ _ h => matrix_linear_le_lem_10 _ fun i => (y i).anti (sub_le_sub_right h _)

theorem convex_measure_le_of_matrix_lem_2 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).suppSumDef (fun j => (v j i : K)) ≤ primePrimeDef_28 v y β a :=
  matrix_le_lem_164 (matrixMatrixDef_262 K v) (fun i => (y i).step (a - β i)) i

theorem convex_measure_prop_of_matrix_sum_lem [DecidableEq ρ] (hm : M.mass_2 = 1) {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) {y : κ → M.F}
    {β sh : κ → ℝ} (h_coeff_eq_hyp_48 : ∀ β', diff_matrix_det_eq_lem v y β + ∑ i, sh i * (β' i - β i) ≤ diff_matrix_det_eq_lem v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (matrixLinearDef_936 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).suppSumDef (fun j => (v j k : K)) ≤ primePrimeDef_28 v y β a)
    (h₂ : ∀ a, c < a → ConvexMeasureNs826.matrixLinearDef_900 (M := M) (primePrimeDef_28 v y β a ⊔ ((y k).step (a - δ - β k)).suppSumDef fun j => (v j k : K)) -
      ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, primePrimeDef_28 v y β' a ≤ primePrimeDef_28 v y β a ⊔ ((y k).step (a - δ - β k)).suppSumDef fun j => (v j k : K) :=
    fun a => matrix_linear_le_lem fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (convex_measure_le_of_matrix_lem_2 v y β a i).trans le_sup_left
  have hint := integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y
  have key := integral_le_of_integrable_lem ((hint β').sub (hint β)) hg matrixLinearDef_936 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := h_coeff_eq_hyp_48 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, diff_matrix_det_eq_lem, diff_matrix_det_eq_lem] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, convex_measure_lt_lem_248]
    linarith
  · have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, convex_measure_lt_lem_248]
    linarith

structure ConvexMeasureNs1236 [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = submodule_abs_le_of_matrix_lem 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ suppSumDef (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def convexMeasureDef_766 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def matrixDef_584 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrix_card_eq_zero_lem [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    IsMatrixMatrixExistsPred18 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem matrix_eq_lem_494 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace ConvexMeasureNs1236
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : ConvexMeasureNs1236 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (val_fld_2606 : 0 < ϑ)
include h

theorem core_arithmetic_eq_zero_lem_2 (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.core_arithmetic_eq_zero_lem_2 ⟨k, hk⟩)

theorem card_sum_le_lem_84 (i : Fin n) : suppSumDef (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_eq_lem_1118 (hm : M.mass_2 = 1) :
    ∑ k, Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 ((y j).step (b j)))
      (fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)),
    Finset.sum_range_sub (fun i => ConvexMeasureNs826.matrixLinearDef_900 (S i)), h.zero, h.last, matrix_linear_prop_lem_628, ConvexMeasureNs826.card_eq_lem_38, hm]
  ring

include hξ val_fld_2606

theorem matrix_le_lem_66 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ primePrimeDef_28 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a := by
  have h_step_hyp_30254 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine matrix_linear_le_lem fun j => le_trans ?_ (convex_measure_le_of_matrix_lem_2 _ _ _ a (.inl j))
    rw [matrix_eq_lem_494]
    refine abs_le_lem_1920 _ ?_
    simp only [convexMeasureDef_766, matrixDef_584, Sum.elim_inl, FilteredRingGrading.convex_measure_eq_lem_7182 hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ h_step_hyp_30254]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (convex_measure_le_of_matrix_lem_2 _ _ _ a (.inr ⟨k, hk⟩)))
    refine abs_le_lem_1920 _ ?_
    simp only [convexMeasureDef_766, matrixDef_584, Sum.elim_inr, FilteredRingGrading.convex_measure_ne_zero_lem_168]
    rw [ite_eq_left (by linarith)]

variable (hm : M.mass_2 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_coeff_eq_hyp_48 : ∀ β', diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) + ∑ i, sh i * (β' i - matrixDef_584 n b ξ ϑ i) ≤
    diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) β')
include hm h_coeff_eq_hyp_48

theorem convex_measure_le_lem_3946 (i : Fin n) : sh (.inr i) ≤ ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) := by
  have hC : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) := sub_nonneg.2 (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (h.core_arithmetic_eq_zero_lem_2 i))
  set C := ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) with h_step_hyp_33144
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' prop_fld_1970 => by
    by_cases h' : a' ≤ c
    · simp [h', prop_fld_1970.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := convex_measure_prop_of_matrix_sum_lem hm (matrix_card_eq_zero_lem v) h_coeff_eq_hyp_48 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) val_fld_2606 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (abs_le_lem_1920 _ le_top).trans ((h.card_sum_le_lem_84 i).trans (h.matrix_le_lem_66 hξ val_fld_2606 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [convexMeasureDef_766, Sum.elim_inr, FilteredRingGrading.convex_measure_ne_zero_lem_168, show matrixDef_584 n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (matrix_linear_le_lem_1252 (h.matrix_le_lem_66 hξ val_fld_2606 i.2.le (by linarith)) _).trans ?_
      rw [h_step_hyp_33144, h.succ i]
      exact le_rfl
    · rw [suppSumDef, CoreArithmeticNs170.Sub.matrix_eq_lem_58, sup_bot_eq, sub_self]

theorem convex_measure_ne_zero_lem_74 (j : ρ) : sh (.inl j) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have h_step_hyp_30254 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (convexMeasureDef_766 n y ξ (.inl j)).step (a - matrixDef_584 n b ξ ϑ (.inl j)) :=
    fun _ _ prop_fld_1970 => (convexMeasureDef_766 n y ξ (.inl j)).anti (sub_le_sub_right prop_fld_1970 _)
  have key := convex_measure_prop_of_matrix_sum_lem hm (matrix_card_eq_zero_lem v) h_coeff_eq_hyp_48 (.inl j)
    (g := fun a => ConvexMeasureNs826.matrixLinearDef_900 ((convexMeasureDef_766 n y ξ (.inl j)).step (a - matrixDef_584 n b ξ ϑ (.inl j))))
    (fun _ _ prop_fld_1970 => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (hanti prop_fld_1970)) (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.matrix_le_lem_66 hξ val_fld_2606 le_rfl ha))
    fun a _ => matrix_linear_le_lem_1156 _ (hanti (sub_le_self a zero_le_one)) (convex_measure_le_of_matrix_lem_2 _ _ _ a _)
  simp only [convexMeasureDef_766, matrixDef_584, Sum.elim_inl, FilteredRingGrading.convex_measure_eq_lem_7182 hξ] at key
  convert key using 3
  field_simp
  ring
end ConvexMeasureNs1236

theorem tendsto_exp_eq_lem_12 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => ConvexMeasureNs826.matrixLinearDef_900 (y.step (b - c / Real.exp t))) atTop (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ CoreArithmeticExtendNs4.tendsto_eq_lem_404 hanti

end ConvexMeasureNs786
end PlacedTensorLiouville
