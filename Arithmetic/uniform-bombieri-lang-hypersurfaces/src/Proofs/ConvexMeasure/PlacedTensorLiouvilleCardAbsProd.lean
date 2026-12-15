module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ComplexAnalyticNs196
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def card_abs_prod_le_lem (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (card_abs_prod_le_lem fun ω => Y ω = a)
def IsConvexMeasureLePred86 (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section core_arithmetic_eq_lem_14920

private theorem convex_measure_le_lem_1600 (p : Ω → Prop) : 0 ≤ card_abs_prod_le_lem p := by
  unfold card_abs_prod_le_lem; positivity

private theorem convex_measure_iff_lem_124 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : card_abs_prod_le_lem p ≤ card_abs_prod_le_lem q := by
  classical
  unfold card_abs_prod_le_lem
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem card_le_lem_204 (p : Ω → Prop) : card_abs_prod_le_lem p ≤ 1 := by
  unfold card_abs_prod_le_lem
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem card_lt_lem_18 (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem card_lt_lem_44 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < card_abs_prod_le_lem p := by
  unfold card_abs_prod_le_lem
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (card_lt_lem_18 ω)
  simpa using h

private theorem combinatorics_graph_lt_lem_822 (Y : Ω → α) (ω : Ω) : 0 < card_abs_prod_le_lem fun ω' => Y ω' = Y ω :=
  card_lt_lem_44 (ω := ω) rfl

private theorem convex_measure_eq_lem_1246 [Nonempty Ω] (p : Ω → Prop) : card_abs_prod_le_lem (fun ω => ¬ p ω) = 1 - card_abs_prod_le_lem p := by
  classical
  have hN := (card_lt_lem_18 (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold card_abs_prod_le_lem
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sum_mem_lem_576 (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a ∧ p ω) = card_abs_prod_le_lem p := by
  classical
  unfold card_abs_prod_le_lem
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sum_le_lem_1210 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) ≤ 1 := by
  have h := sum_mem_lem_576 Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ card_le_lem_204 _

private theorem card_sum_mem_lem_60 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, card_abs_prod_le_lem, div_mul_eq_mul_div]

private theorem card_sum_eq_lem_32 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = card_abs_prod_le_lem p * x + card_abs_prod_le_lem (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, card_abs_prod_le_lem, card_abs_prod_le_lem,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem card_sum_eq_lem_40 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (card_lt_lem_18 (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem convex_measure_le_lem_610 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem log_card_sum_eq_lem_2 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [card_sum_mem_lem_60 Y (fun a => -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem convex_measure_eq_zero_lem_626 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [log_card_sum_eq_lem_2]

private theorem convex_measure_eq_zero_lem_80 [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : IsConvexMeasureLePred86 Y Z = 0 := by
  simp [IsConvexMeasureLePred86, convex_measure_eq_zero_lem_626]

private theorem log_card_sum_le_lem_82 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2]
  exact convex_measure_le_lem_610 fun ω => neg_le_neg (Real.log_le_log (combinatorics_graph_lt_lem_822 Z ω) (convex_measure_iff_lem_124 fun ω' => h ω' ω))

private theorem log_card_sum_le_lem_8 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp [convex_measure_eq_zero_lem_626]
  have matrix_linear_exists_lem_288 : ∀ ω, -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (card_abs_prod_le_lem fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (combinatorics_graph_lt_lem_822 Y ω))
    rw [Real.log_div (hq ω).ne' (combinatorics_graph_lt_lem_822 Y ω).ne'] at h
    linarith
  have h_eq_hyp_4880 : (∑ ω, q (Y ω) / card_abs_prod_le_lem fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [card_sum_mem_lem_60 Y (fun a => q a / card_abs_prod_le_lem fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := convex_measure_le_lem_610 matrix_linear_exists_lem_288
  rw [← log_card_sum_eq_lem_2, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, card_sum_eq_lem_40] at h
  linarith

private theorem log_card_sum_le_lem_62 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    IsConvexMeasureLePred86 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have IsConvexMeasureExistsPred82 : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := log_card_sum_le_lem_8 (fun ω => (Y ω, Z ω)) (fun x => card_abs_prod_le_lem (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (combinatorics_graph_lt_lem_822 Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨IsConvexMeasureExistsPred82 ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (convex_measure_le_lem_1600 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_le_lem_1210 Z IsConvexMeasureExistsPred82)
      change ∑ a ∈ s b, card_abs_prod_le_lem (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (convex_measure_le_lem_1600 _) (h1 b))
  have hsplit : ∀ ω, -Real.log (card_abs_prod_le_lem (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (card_abs_prod_le_lem fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (combinatorics_graph_lt_lem_822 Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← log_card_sum_eq_lem_2] at h
  rw [IsConvexMeasureLePred86]
  linarith

private theorem log_card_ne_lem_6 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp [convex_measure_eq_zero_lem_80, card_abs_prod_le_lem]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := convex_measure_le_lem_1600 _
  have prop_fld_734 : ε ≤ 1 := card_le_lem_204 _
  have hright : card_abs_prod_le_lem (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := convex_measure_eq_lem_1246 _
  have h := log_card_sum_le_lem_62 Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (card_lt_lem_44 (ω := ω) hω) hk
      · exact hright ▸ card_lt_lem_44 (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 prop_fld_734])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h_card_ne_hyp_6 : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have h_card_ne_hyp_2 : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right h_card_ne_hyp_6 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right h_card_ne_hyp_2 (sub_nonneg.2 prop_fld_734)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [card_sum_eq_lem_32, hright, ← hε] at h
  have diff_on_diff_exists_lem_8 : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem log_card_abs_le_lem_6 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simpa only [convex_measure_eq_zero_lem_626] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := log_card_sum_le_lem_8 Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [card_sum_eq_lem_40, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end core_arithmetic_eq_lem_14920

theorem convex_measure_le_lem_1308 (Y : Ω → α) (Z : Ω → β) : IsConvexMeasureLePred86 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [log_card_sum_eq_lem_2]
  exact log_card_sum_le_lem_62 Y Z (fun a _ => card_abs_prod_le_lem fun ω => Y ω = a) (combinatorics_graph_lt_lem_822 Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => convex_measure_le_lem_1600 _) fun _ => sum_le_lem_1210 Y hY
theorem coreArithmeticDef_620 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  log_card_ne_lem_6 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem convex_measure_le_lem_3616 (p : Ω → Prop) : 0 ≤ card_abs_prod_le_lem p := convex_measure_le_lem_1600 p
theorem convex_measure_le_lem_142 (p : Ω → Prop) : card_abs_prod_le_lem p ≤ 1 := card_le_lem_204 p
theorem log_le_lem_1278 (Y : Ω → α) : 0 ≤ H Y := by
  rw [log_card_sum_eq_lem_2]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (convex_measure_le_lem_3616 _) (convex_measure_le_lem_142 _)))
    (Nat.cast_nonneg _)
theorem convex_measure_iff_lem_152 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  log_card_sum_le_lem_82 h
theorem convex_measure_eq_lem_5230 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (convex_measure_iff_lem_152 fun ω ω' => (h ω ω').1) (convex_measure_iff_lem_152 fun ω ω' => (h ω ω').2)
theorem convex_measure_eq_lem_2154 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, card_abs_prod_le_lem (fun ω' => p (e ω')) = card_abs_prod_le_lem p := fun p => by
    unfold card_abs_prod_le_lem
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem log_card_sum_le_lem_20 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  log_card_abs_le_lem_6 Y fun _ => Finset.mem_univ _
theorem log_card_sum_eq_lem_18 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = Y ω)) / Fintype.card Ω := log_card_sum_eq_lem_2 Y
theorem log_card_eq_lem_12 [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, card_abs_prod_le_lem (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [log_card_sum_eq_lem_2]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact card_sum_eq_lem_40 _
theorem convex_measure_le_lem_106 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := convex_measure_le_lem_1308 Y Z
  rw [IsConvexMeasureLePred86] at this; linarith
theorem convex_measure_eq_lem_5490 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, card_abs_prod_le_lem (fun ω => Y ω = a ∧ Z ω = b) =
    card_abs_prod_le_lem (fun ω => Y ω = a) * card_abs_prod_le_lem fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2 Y, log_card_sum_eq_lem_2 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (combinatorics_graph_lt_lem_822 Y ω).ne' (combinatorics_graph_lt_lem_822 Z ω).ne', neg_add]
theorem log_card_ne_lem_4 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := log_card_ne_lem_6 Y Z f s hs
end ComplexAnalyticNs196

end PlacedTensorLiouville
