module
public import Proofs.Finset.LogFinsetSum3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.ConvexLogNs
open Finset Real LogFinsetNs3
open scoped Classical

variable {Ω β : Type}

theorem aux_eq_lem_8289 (μ : aux_sym_4778 Ω) (E F : Ω → Prop) :
    μ.aux_sym_10912 (fun ω => E ω ∧ F ω) + μ.aux_sym_10912 (fun ω => ¬ E ω ∧ F ω) = μ.aux_sym_10912 F := by
  unfold aux_sym_4778.aux_sym_10912
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem sum_eq_lem_729 (μ : aux_sym_4778 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.aux_sym_6188 (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) + negMulLog (μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold aux_sym_4778.aux_sym_6188
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold aux_sym_4778.aux_sym_10912; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.aux_sym_10912 fun ω => (B ω, Y ω) = p) = 0 := by
      unfold aux_sym_4778.aux_sym_10912
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem aux_eq_lem_15023 (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem sum_eq_lem_809 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (Y : Ω → β) :
    μ.auxDef_13926 B Y = ∑ y ∈ μ.supp.image Y, (μ.aux_sym_10912 fun ω => Y ω = y) *
      binEntropy ((μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) / μ.aux_sym_10912 fun ω => Y ω = y) := by
  unfold aux_sym_4778.auxDef_13926
  rw [sum_eq_lem_729]
  unfold aux_sym_4778.aux_sym_6188
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := aux_eq_lem_8289 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← aux_eq_lem_15023 _ _ ha (by linarith)]
  have : (μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y) = (μ.aux_sym_10912 fun ω => Y ω = y) - μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem sum_eq_lem_695 (μ : aux_sym_4778 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.aux_sym_10912 (fun ω => E ω ∧ Y ω = y) = μ.aux_sym_10912 E := by
  unfold aux_sym_4778.aux_sym_10912
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem aux_eq_lem_11500 (p : ℝ) : logDef_113 p = p + negMulLog p := by
  simp only [logDef_113, negMulLog]; ring

theorem aux_le_lem_142 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ logDef_113 p := by
  rw [aux_eq_lem_11500]; linarith [negMulLog_nonneg h0 h1]

theorem aux_le_lem_1315 {p : ℝ} (h0 : 0 ≤ p) : logDef_113 p ≤ 1 := by
  rw [aux_eq_lem_11500]; linarith [negMulLog_le_one_sub_self h0]

theorem convex_lem_2 : ConcaveOn ℝ (Set.Ici 0) logDef_113 := by
  have : logDef_113 = fun p => id p + negMulLog p := funext aux_eq_lem_11500
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem aux_le_lem_5835 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    logDef_113 x ≤ logDef_113 y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (aux_le_lem_1315 hx).trans (by simp [logDef_113])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have aux_sym_9449 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have aux_sym_799 : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have aux_sym_8036 : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have h_step_50466 : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := convex_lem_2.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) aux_sym_9449 aux_sym_799
      (by ring)
    simp only [smul_eq_mul] at this
    rw [h_step_50466] at this
    have h1 : logDef_113 1 = 1 := by simp [logDef_113]
    rw [h1] at this
    have := aux_le_lem_1315 hx
    nlinarith

theorem aux_le_lem_1268 {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ logDef_113 p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, aux_eq_lem_11500]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem aux_le_lem_10126 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ logDef_113 (2 * p * (1 - p)) := by
  have aux_sym_1386 : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (aux_le_lem_1268 h1).trans
      (aux_le_lem_5835 h0 (by nlinarith) aux_sym_1386)
  · rw [← binEntropy_one_sub]
    exact (aux_le_lem_1268 (by linarith)).trans
      (aux_le_lem_5835 (by linarith) (by nlinarith) aux_sym_1386)

theorem aux_le_lem_3023 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    logDef_113 p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [logDef_113]
  have aux_sym_2961 : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have aux_sym_7560 : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left aux_sym_2961 (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 aux_sym_7560
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [logDef_113, negMulLog]
  nlinarith

theorem sum_le_lem_434 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (Y : Ω → β)
    (h_step_35556 : ∀ y, 2 * μ.aux_sym_10912 (fun ω => B ω ∧ Y ω = y) ≤ μ.aux_sym_10912 fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.aux_sym_10912 fun ω => Y ω = y) *
      logDef_113 ((μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) / μ.aux_sym_10912 fun ω => Y ω = y)) / 2 ≤ μ.auxDef_13926 B Y := by
  rw [sum_eq_lem_809 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.aux_sym_10912 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) / (μ.aux_sym_10912 fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [h_step_35556 y]
  have := aux_le_lem_3023 (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem aux_le_lem_6005 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (Y : Ω → β)
    (h_step_35556 : ∀ y, 2 * μ.aux_sym_10912 (fun ω => B ω ∧ Y ω = y) ≤ μ.aux_sym_10912 fun ω => Y ω = y) :
    μ.aux_sym_10912 B ≤ 2 * μ.auxDef_13926 B Y := by
  have h := sum_le_lem_434 μ hμ B Y h_step_35556
  rw [← sum_eq_lem_695 μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.aux_sym_10912 (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.aux_sym_10912 fun ω => Y ω = y) *
        logDef_113 ((μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) / μ.aux_sym_10912 fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.aux_sym_10912 fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.aux_sym_10912 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := aux_eq_lem_8289 μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.aux_sym_10912 fun ω => B ω ∧ Y ω = y) / (μ.aux_sym_10912 fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (aux_le_lem_142 (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end AuxNs3019.AuxNs6261.ConvexLogNs
