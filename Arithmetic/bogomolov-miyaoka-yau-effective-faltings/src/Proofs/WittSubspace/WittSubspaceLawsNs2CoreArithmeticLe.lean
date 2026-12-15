import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace WittSubspaceNs762

lemma core_arithmetic_le_lem_60 {E : Type} [Field E] [NumberField E] (x : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ᶠ v : FinitePlace E, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

lemma prod_le_lem_42 {ι : Type} [Fintype ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∀ i, f i ≤ 1) (a : ι) : ∏ i, f i ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact mul_le_of_le_one_right (h0 a) (Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

lemma log_abs_eq_lem_32 {x : ℝ} (hx : 0 < x) : -Real.log (min 1 x) = Real.posLog x⁻¹ := by
  rw [Real.posLog_apply, Real.log_inv]
  rcases le_total 1 x with h | h
  · have := Real.log_nonneg h
    rw [min_eq_left h, Real.log_one, max_eq_left (by linarith)]
    simp
  · have := Real.log_nonpos hx.le h
    rw [min_eq_right h, max_eq_right (by linarith)]

lemma inf_place_log_height_le_of_sum_lem_4 {E : Type} [Field E] [NumberField E] (c : E) :
    ∑ v : InfinitePlace E, (v.mult : ℝ) * (Real.posLog (v c) + Real.posLog (v c⁻¹)) ≤
      2 * Height.logHeight₁ c := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 := core_arithmetic_le_lem_60 c
  have h2 := core_arithmetic_le_lem_60 c⁻¹
  rw [Height.logHeight₁_inv] at h2
  linarith

end WittSubspaceNs762

theorem WittSubspaceNs762 : IsWittSubspaceEqPred452 := by
  intro hP N₀
  refine ⟨4 * N₀ ^ 2 + 1, ?_⟩
  intro E _ _ _ s hs b hb
  set H := ht fun i => up (b i) with hH
  have H0 : 0 ≤ H :=
    (hP.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have h_mem_hyp_2858 : ∀ i : Fin s, Height.logHeight₁ (b i) ≤ finrank ℚ E * H :=
    fun i => hP.part.2 E (Fin s) b i
  have hc : ∀ p : Fin s × Fin s,
      Height.logHeight₁ (b p.1 - b p.2) ≤ finrank ℚ E * (Real.log 2 + 2 * H) := by
    intro p
    have h1 := Height.logHeight₁_sub_le (b p.1) (b p.2)
    rw [NumberField.totalWeight_eq_finrank] at h1
    have := h_mem_hyp_2858 p.1
    have := h_mem_hyp_2858 p.2
    nlinarith
  let d : InfinitePlace E → Fin s × Fin s → ℝ := fun v p => v (b p.1 - b p.2)
  have d0 : ∀ v p, 0 ≤ d v p := fun v p => show 0 ≤ v.1 _ from v.1.nonneg _
  have finrank_lt_lem_46 : ∀ v (p : Fin s × Fin s), p.2 ≠ p.1 → 0 < d v p := fun v p h =>
    InfinitePlace.pos_iff.2 (sub_ne_zero.2 fun e => h (hb e).symm)
  let f : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
    if p.2 = p.1 then 1 else min 1 (d v p)
  have linear_recurrence_eq_lem_96 : ∀ v p, 0 < f v p := by
    intro v p
    simp only [f]
    split_ifs with h
    · exact one_pos
    · exact lt_min one_pos (finrank_lt_lem_46 v p h)
  have f1 : ∀ v p, f v p ≤ 1 := by
    intro v p
    simp only [f]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have h_log_hyp_34 : ∀ v p, -Real.log (f v p) = Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
    intro v p
    simp only [f]
    split_ifs with h
    · rw [h, sub_self, inv_zero, map_zero]
      simp
    · rw [map_inv₀]
      exact WittSubspaceNs762.log_abs_eq_lem_32 (finrank_lt_lem_46 v p h)
  let r : InfinitePlace E → ℝ := fun v => ∏ p, f v p
  let R : InfinitePlace E → ℝ := fun v => 1 + ∑ p, d v p
  have abelianHeightsDef_526 : ∀ v, 0 < r v := fun v => Finset.prod_pos fun p _ => linear_recurrence_eq_lem_96 v p
  have r1 : ∀ v, r v ≤ 1 := fun v =>
    Finset.prod_le_one₀ (fun p _ => (linear_recurrence_eq_lem_96 v p).le) fun p _ => f1 v p
  have ArtinGaloisNs1956 : ∀ v, 1 ≤ R v := fun v =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => d0 v p)
  refine ⟨r, R, fun v => ⟨(r1 v).trans (ArtinGaloisNs1956 v), abelianHeightsDef_526 v, fun i j hij => ⟨?_, ?_⟩⟩, ?_⟩
  · calc r v ≤ f v (i, j) :=
          WittSubspaceNs762.prod_le_lem_42 _ (fun p => (linear_recurrence_eq_lem_96 v p).le) (f1 v) (i, j)
      _ ≤ v (b i - b j) := by
          show (if j = i then (1 : ℝ) else min 1 (v (b i - b j))) ≤ _
          simp only [hij, ↓reduceIte]
          exact min_le_right _ _
  · exact (Finset.single_le_sum (fun p _ => d0 v p) (Finset.mem_univ (i, j))).trans
      (le_add_of_nonneg_left zero_le_one)
  · have key : ∀ v : InfinitePlace E, Real.log (R v / r v) ≤
        Real.log 2 + Real.log ((s : ℝ) * s) +
          ∑ p : Fin s × Fin s,
            (Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹))) := by
      intro v
      have hR : Real.log (R v) ≤
          Real.log 2 + Real.log ((s : ℝ) * s) +
            ∑ p : Fin s × Fin s, Real.posLog (v (b p.1 - b p.2)) := by
        rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith [ArtinGaloisNs1956 v])]; exact ArtinGaloisNs1956 v)]
        show Real.posLog (1 + ∑ p, d v p) ≤ _
        have h1 := Real.posLog_add (x := 1) (y := ∑ p, d v p)
        have h2 := Real.posLog_sum Finset.univ (d v)
        simp only [Real.posLog_one, add_zero, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] at h1 h2
        push_cast at h2
        linarith
      have hr : Real.log (r v) = -∑ p : Fin s × Fin s, Real.posLog (v ((b p.1 - b p.2)⁻¹)) := by
        rw [Real.log_prod fun p _ => (linear_recurrence_eq_lem_96 v p).ne', ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← h_log_hyp_34 v p, neg_neg]
      rw [Real.log_div (by linarith [ArtinGaloisNs1956 v]) (abelianHeightsDef_526 v).ne', hr, Finset.sum_add_distrib]
      linarith
    have h_step_hyp_6248 : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    set g : InfinitePlace E → Fin s × Fin s → ℝ := fun v p =>
      Real.posLog (v (b p.1 - b p.2)) + Real.posLog (v ((b p.1 - b p.2)⁻¹)) with hg
    set a0 : ℝ := Real.log 2 + Real.log ((s : ℝ) * s) with ha0
    have e1 : ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) =
        finrank ℚ E * a0 + ∑ p, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p := by
      rw [Finset.sum_comm, ← h_step_hyp_6248, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [mul_add, Finset.mul_sum]
    have e2 : ∑ p : Fin s × Fin s, ∑ v : InfinitePlace E, (v.mult : ℝ) * g v p ≤
        ∑ p : Fin s × Fin s, 2 * (finrank ℚ E * (Real.log 2 + 2 * H)) :=
      Finset.sum_le_sum fun p _ =>
        (WittSubspaceNs762.inf_place_log_height_le_of_sum_lem_4 (b p.1 - b p.2)).trans (by linarith [hc p])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul] at e2
    push_cast at e2
    have step : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (R v / r v) ≤
        ∑ v : InfinitePlace E, (v.mult : ℝ) * (a0 + ∑ p, g v p) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (key v) (Nat.cast_nonneg _)
    have hs' : (s : ℝ) ≤ N₀ := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hss : (s : ℝ) * s ≤ (N₀ : ℝ) ^ 2 := by nlinarith
    have h_step_hyp_59286 : Real.log ((s : ℝ) * s) ≤ (s : ℝ) * s := Real.log_le_self (by positivity)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith
    have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have IsPolyCoeffNatDegLePred6 : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
    have core_arithmetic_prop_lem_2620 : a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H)) ≤ (4 * N₀ ^ 2 + 1) * (H + 1) := by
      rw [ha0]
      have : (s : ℝ) * s * H ≤ (N₀ : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_right hss H0
      have : (s : ℝ) * s * Real.log 2 ≤ (N₀ : ℝ) ^ 2 * 1 :=
        mul_le_mul hss polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_884 (by positivity)
      nlinarith
    calc ∑ v, (v.mult : ℝ) * Real.log (R v / r v)
        ≤ finrank ℚ E * a0 + (s : ℝ) * s * (2 * (finrank ℚ E * (Real.log 2 + 2 * H))) := by
          linarith
      _ = finrank ℚ E * (a0 + (s : ℝ) * s * (2 * (Real.log 2 + 2 * H))) := by ring
      _ ≤ finrank ℚ E * ((4 * N₀ ^ 2 + 1) * (H + 1)) := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 IsPolyCoeffNatDegLePred6
      _ = _ := by ring

end Arithmetic2.Parshin.WittSubspaceLawsNs2
