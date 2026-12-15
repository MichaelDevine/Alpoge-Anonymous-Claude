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

private theorem card_eq_lem_230 (p : Ω → Prop) [DecidablePred p] :
    card_abs_prod_le_lem p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold card_abs_prod_le_lem; congr

private theorem convex_measure_le_lem_1600 (p : Ω → Prop) : 0 ≤ card_abs_prod_le_lem p := by
  unfold card_abs_prod_le_lem; positivity

private theorem card_le_lem_204 (p : Ω → Prop) : card_abs_prod_le_lem p ≤ 1 := by
  unfold card_abs_prod_le_lem
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem convex_measure_iff_lem_124 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : card_abs_prod_le_lem p ≤ card_abs_prod_le_lem q := by
  classical
  rw [card_eq_lem_230, card_eq_lem_230]
  gcongr
  exact h _

private theorem card_lt_lem_44 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < card_abs_prod_le_lem p := by
  classical
  rw [card_eq_lem_230]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem combinatorics_graph_lt_lem_822 (Y : Ω → α) (ω : Ω) : 0 < card_abs_prod_le_lem fun ω' => Y ω' = Y ω :=
  card_lt_lem_44 (rfl : Y ω = Y ω)

private theorem convex_measure_eq_lem_1246 [Nonempty Ω] (p : Ω → Prop) : card_abs_prod_le_lem (fun ω => ¬ p ω) = 1 - card_abs_prod_le_lem p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [card_eq_lem_230, card_eq_lem_230, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem combinatorics_graph_eq_lem_4750 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    card_abs_prod_le_lem (fun ω' => p (e ω')) = card_abs_prod_le_lem p := by
  classical
  rw [card_eq_lem_230, card_eq_lem_230, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem card_sum_mem_lem_60 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [card_eq_lem_230, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem card_sum_eq_lem_32 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = card_abs_prod_le_lem p * x + card_abs_prod_le_lem (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_eq_lem_230, card_eq_lem_230 (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem card_sum_eq_lem_40 [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem convex_measure_le_lem_610 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem sum_le_lem_1210 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) ≤ 1 := by
  have h := card_sum_mem_lem_60 Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem log_card_sum_eq_lem_2 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [card_sum_mem_lem_60 Y (fun a => -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem convex_measure_eq_zero_lem_626 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem log_card_sum_le_lem_82 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2]
  apply convex_measure_le_lem_610
  intro ω
  exact neg_le_neg (Real.log_le_log (combinatorics_graph_lt_lem_822 Z ω) (convex_measure_iff_lem_124 fun ω' h_step_hyp_25444 => h ω' ω h_step_hyp_25444))

private theorem log_card_sum_le_lem_8 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [card_sum_mem_lem_60 Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (card_abs_prod_le_lem fun ω => Y ω = a) +
      ((card_abs_prod_le_lem fun ω => Y ω = a) - q a) ≤ (card_abs_prod_le_lem fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := combinatorics_graph_lt_lem_822 Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (card_abs_prod_le_lem fun ω' => Y ω' = Y ω) * (q (Y ω) / (card_abs_prod_le_lem fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - card_abs_prod_le_lem fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      card_abs_prod_le_lem fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
    · simp
    have h := card_sum_mem_lem_60 Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem log_card_sum_le_lem_62 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    IsConvexMeasureLePred86 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have IsConvexMeasureExistsPred82 : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (card_abs_prod_le_lem fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (card_abs_prod_le_lem fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (card_abs_prod_le_lem fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, card_abs_prod_le_lem fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (convex_measure_le_lem_1600 _) (h1 b)
      _ ≤ 1 := sum_le_lem_1210 Z IsConvexMeasureExistsPred82
  have hg := log_card_sum_le_lem_8 (fun ω => (Y ω, Z ω)) (fun x => (card_abs_prod_le_lem fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (combinatorics_graph_lt_lem_822 Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, IsConvexMeasureExistsPred82 ω⟩) (fun x _ => mul_nonneg (convex_measure_le_lem_1600 _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((card_abs_prod_le_lem fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (card_abs_prod_le_lem fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (combinatorics_graph_lt_lem_822 Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← log_card_sum_eq_lem_2 Z] at hg
  unfold IsConvexMeasureLePred86
  linarith

private theorem log_card_ne_lem_6 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp [IsConvexMeasureLePred86, convex_measure_eq_zero_lem_626, card_abs_prod_le_lem]
  have h_step_hyp_41136 : Ω := h_step_hyp_61992.some
  set ε := card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω) with hε
  have mvpoly_poly_supp_mem_lem_114 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_step_hyp_41136⟩
  have hε0 : 0 ≤ ε := convex_measure_le_lem_1600 _
  have prop_fld_734 : ε ≤ 1 := card_le_lem_204 _
  have hn : card_abs_prod_le_lem (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have h_step_hyp_7150 : card_abs_prod_le_lem (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := convex_measure_eq_lem_1246 (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 mvpoly_poly_supp_mem_lem_114.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := card_lt_lem_44 (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (card_lt_lem_44 (p := fun ω => Y ω ≠ f (Z ω)) h) mvpoly_poly_supp_mem_lem_114
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ mvpoly_poly_supp_mem_lem_114.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := log_card_sum_le_lem_62 Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, card_sum_eq_lem_32 (fun ω => Y ω = f (Z ω)), h_step_hyp_7150, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz mvpoly_poly_supp_mem_lem_114.ne']
    ring

private theorem log_card_abs_le_lem_6 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · rw [convex_measure_eq_zero_lem_626]
    exact Real.log_natCast_nonneg _
  have mvpoly_poly_supp_mem_lem_114 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs h_step_hyp_61992.some⟩
  have h := log_card_sum_le_lem_8 Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel mvpoly_poly_supp_mem_lem_114.ne']))
  rwa [card_sum_eq_lem_40, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end core_arithmetic_eq_lem_14920

theorem convex_measure_le_lem_1308 (Y : Ω → α) (Z : Ω → β) : IsConvexMeasureLePred86 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := log_card_sum_le_lem_62 Y Z (fun a _ => card_abs_prod_le_lem fun ω => Y ω = a) (fun ω => combinatorics_graph_lt_lem_822 Y ω) _ hY
    (fun _ _ => convex_measure_le_lem_1600 _) (fun _ => sum_le_lem_1210 Y hY)
  rwa [← log_card_sum_eq_lem_2 Y] at h
theorem coreArithmeticDef_620 [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := log_card_ne_lem_6 Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem convex_measure_le_lem_3616 (p : Ω → Prop) : 0 ≤ card_abs_prod_le_lem p := convex_measure_le_lem_1600 p
theorem convex_measure_le_lem_142 (p : Ω → Prop) : card_abs_prod_le_lem p ≤ 1 := card_le_lem_204 p
theorem log_le_lem_1278 (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (convex_measure_le_lem_1600 _) (card_le_lem_204 _)
theorem convex_measure_iff_lem_152 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := log_card_sum_le_lem_82 h
theorem convex_measure_eq_lem_5230 {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (log_card_sum_le_lem_82 fun ω ω' => (h ω ω').1) (log_card_sum_le_lem_82 fun ω ω' => (h ω ω').2)
theorem convex_measure_eq_lem_2154 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (combinatorics_graph_eq_lem_4750 e fun x => Y x = Y (e ω))
theorem log_card_sum_le_lem_20 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := log_card_abs_le_lem_6 Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem log_card_sum_eq_lem_18 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (card_abs_prod_le_lem fun ω' => Y ω' = Y ω)) / Fintype.card Ω := log_card_sum_eq_lem_2 Y
theorem log_card_eq_lem_12 [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, card_abs_prod_le_lem (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [log_card_sum_eq_lem_2]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact card_sum_eq_lem_40 _
theorem convex_measure_le_lem_106 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := convex_measure_le_lem_1308 Y Z
  unfold IsConvexMeasureLePred86 at h
  linarith
theorem convex_measure_eq_lem_5490 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, card_abs_prod_le_lem (fun ω => Y ω = a ∧ Z ω = b) =
    card_abs_prod_le_lem (fun ω => Y ω = a) * card_abs_prod_le_lem fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [log_card_sum_eq_lem_2, log_card_sum_eq_lem_2 Y, log_card_sum_eq_lem_2 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (card_abs_prod_le_lem fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (card_abs_prod_le_lem fun ω' => Y ω' = Y ω) * card_abs_prod_le_lem fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (combinatorics_graph_lt_lem_822 Y ω).ne' (combinatorics_graph_lt_lem_822 Z ω).ne']
  ring
theorem log_card_ne_lem_4 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    IsConvexMeasureLePred86 Y Z ≤ Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) +
      (card_abs_prod_le_lem fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := log_card_ne_lem_6 Y Z f s hs
end ComplexAnalyticNs196

end PlacedTensorLiouville
