module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.ComplexAnalyticNs196
variable {Ω α β : Type*} [Fintype Ω]

private theorem card_lt_lem_44 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < card_abs_prod_le_lem p := by
  classical
  exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩)
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem card_sum_mem_lem_60 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) (fun ω _ => hs ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]]
  simp [card_abs_prod_le_lem, div_mul_eq_mul_div]

private theorem sum_mem_lem_1544 [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) = 1 := by
  simpa [Fintype.card_ne_zero] using (card_sum_mem_lem_60 Y (fun _ => (1 : ℝ)) hs).symm

private theorem log_le_lem_212 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq]
  have hq := h hp
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [← Real.log_div hq.ne' hp.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le).trans_eq e,
    fun he => by_contra fun hpq => ?_⟩
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity)
    fun h1 => hpq ((div_eq_one_iff_eq hp.ne').1 h1).symm) hp
  linarith

theorem combinatorics_graph_mem_of_log_card_lem [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω))
    (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) :
    ∀ a ∈ s, card_abs_prod_le_lem (fun ω => Y ω = a) = q a := by
  rw [log_card_sum_eq_lem_18, card_sum_mem_lem_60 Y (fun a => -Real.log (card_abs_prod_le_lem fun ω => Y ω = a)) hs,
    card_sum_mem_lem_60 Y (fun a => -Real.log (q a)) hs] at e
  have hpos : ∀ a, 0 < card_abs_prod_le_lem (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    obtain ⟨ω, rfl⟩ : ∃ ω, Y ω = a := by
      by_contra! coeff_ne_zero_of_val_lem
      exact ha.ne' (by simp [card_abs_prod_le_lem, coeff_ne_zero_of_val_lem])
    exact hq ω
  have hm := fun a ha => log_le_lem_212 (convex_measure_le_lem_3616 fun ω => Y ω = a) (h0 a ha) (hpos a)
  by_contra! ⟨a, ha, coeff_ne_zero_of_val_lem⟩
  have := Finset.sum_lt_sum (fun a ha => (hm a ha).1)
    ⟨a, ha, (hm a ha).1.lt_of_ne (mt (hm a ha).2 coeff_ne_zero_of_val_lem)⟩
  simp only [Finset.sum_sub_distrib, mul_sub, h1, sum_mem_lem_1544 Y hs] at this
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

theorem combinatorics_graph_eq_lem_3342 {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z)
    (a : α) (b : β) :
    card_abs_prod_le_lem (fun ω => Y ω = a ∧ Z ω = b) = card_abs_prod_le_lem (fun ω => Y ω = a) * card_abs_prod_le_lem fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp [card_abs_prod_le_lem, Fintype.card_eq_zero]
  have polynomial_rings_eq_lem_6492 : ∀ ω, 0 < card_abs_prod_le_lem fun ω' => Y ω' = Y ω := fun ω => card_lt_lem_44 (ω := ω) rfl
  have h_step_hyp_54236 : ∀ ω, 0 < card_abs_prod_le_lem fun ω' => Z ω' = Z ω := fun ω => card_lt_lem_44 (ω := ω) rfl
  have sumDef_106 : ∀ ω, Y ω ∈ Finset.univ.image Y := by simp
  have mZ : ∀ ω, Z ω ∈ Finset.univ.image Z := by simp
  have key := combinatorics_graph_mem_of_log_card_lem (fun ω => (Y ω, Z ω))
    (fun x => card_abs_prod_le_lem (fun ω => Y ω = x.1) * card_abs_prod_le_lem (fun ω => Z ω = x.2)) (fun ω => mul_pos (polynomial_rings_eq_lem_6492 ω) (h_step_hyp_54236 ω))
    (Finset.univ.image Y ×ˢ Finset.univ.image Z) (fun ω => Finset.mem_product.2 ⟨sumDef_106 ω, mZ ω⟩)
    (fun x _ => mul_nonneg (convex_measure_le_lem_3616 _) (convex_measure_le_lem_3616 _)) ?_ ?_
  · by_cases hab : a ∈ Finset.univ.image Y ∧ b ∈ Finset.univ.image Z
    · rw [← key (a, b) (Finset.mem_product.2 hab)]
      simp
    rcases not_and_or.1 hab with h | h <;> simp_all [card_abs_prod_le_lem]
  · rw [Finset.sum_product]
    simp only [← Finset.mul_sum, sum_mem_lem_1544 Z mZ, mul_one, sum_mem_lem_1544 Y sumDef_106]
  · rw [h, log_card_sum_eq_lem_18 Y, log_card_sum_eq_lem_18 Z, ← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ => by
      rw [Real.log_mul (polynomial_rings_eq_lem_6492 ω).ne' (h_step_hyp_54236 ω).ne']
      ring)

end PlacedTensorLiouville.ComplexAnalyticNs196
