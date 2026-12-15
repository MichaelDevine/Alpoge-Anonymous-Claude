module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProd

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ComplexAnalyticNs196
variable {Ω α β : Type*} [Fintype Ω]

private theorem convex_measure_eq_zero_lem_322 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : card_abs_prod_le_lem p = card_abs_prod_le_lem q :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))

private theorem card_lt_lem_44 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < card_abs_prod_le_lem p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))

private theorem convex_measure_eq_zero_of_supp_lem_12 {p : Ω → Prop} (h : ∀ ω, ¬p ω) : card_abs_prod_le_lem p = 0 := by
  simp [card_abs_prod_le_lem, h]

private theorem card_sum_mem_lem_60 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, card_abs_prod_le_lem, div_mul_eq_mul_div]

private theorem sum_mem_lem_1544 [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) = 1 := by
  simpa using (card_sum_mem_lem_60 Y (fun _ => 1) hs).symm

private theorem log_le_lem_212 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e : q - p = p * (q / p - 1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne' : q / p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)

theorem combinatorics_graph_mem_of_log_card_lem [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) : ∀ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) = q a := by
  have pos : ∀ a, 0 < card_abs_prod_le_lem (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (convex_measure_eq_zero_of_supp_lem_12 fun ω e => h (e ▸ hq ω))
  have term := fun a ha => log_le_lem_212 (convex_measure_le_lem_3616 fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [log_card_sum_eq_lem_18, card_sum_mem_lem_60 Y (fun a => -Real.log (card_abs_prod_le_lem fun ω => Y ω = a)) hs,
    card_sum_mem_lem_60 Y (fun a => -Real.log (q a)) hs] at e
  have total : ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) * (Real.log (q a) - Real.log (card_abs_prod_le_lem fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a - card_abs_prod_le_lem fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, sum_mem_lem_1544 Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)

theorem combinatorics_graph_eq_lem_3342 {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z) (a : α) (b : β) :
    card_abs_prod_le_lem (fun ω => Y ω = a ∧ Z ω = b) = card_abs_prod_le_lem (fun ω => Y ω = a) * card_abs_prod_le_lem fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp [card_abs_prod_le_lem]
  have hY : ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have IsConvexMeasureExistsPred82 : ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have h_lt_hyp_958 : ∀ ω, 0 < card_abs_prod_le_lem fun ω' => Y ω' = Y ω := fun ω => card_lt_lem_44 (ω := ω) rfl
  have h_lt_hyp_2032 : ∀ ω, 0 < card_abs_prod_le_lem fun ω' => Z ω' = Z ω := fun ω => card_lt_lem_44 (ω := ω) rfl
  rw [convex_measure_eq_zero_lem_322 (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine combinatorics_graph_mem_of_log_card_lem (fun ω => (Y ω, Z ω)) (fun c => card_abs_prod_le_lem (fun ω => Y ω = c.1) * card_abs_prod_le_lem fun ω => Z ω = c.2)
    (fun ω => mul_pos (h_lt_hyp_958 ω) (h_lt_hyp_2032 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (IsConvexMeasureExistsPred82 ω))
    (fun _ _ => mul_nonneg (convex_measure_le_lem_3616 _) (convex_measure_le_lem_3616 _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => card_abs_prod_le_lem (fun ω => Y ω = a) * card_abs_prod_le_lem fun ω => Z ω = b), ← Finset.sum_mul_sum,
      sum_mem_lem_1544 Y hY, sum_mem_lem_1544 Z IsConvexMeasureExistsPred82, one_mul]
  · simp only [fun ω => Real.log_mul (h_lt_hyp_958 ω).ne' (h_lt_hyp_2032 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, log_card_sum_eq_lem_18 Y, log_card_sum_eq_lem_18 Z]

end PlacedTensorLiouville.ComplexAnalyticNs196
