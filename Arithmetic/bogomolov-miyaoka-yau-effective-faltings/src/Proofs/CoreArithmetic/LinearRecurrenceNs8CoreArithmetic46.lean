import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter
open scoped NNReal Classical

namespace CoreArithmeticNs770

theorem core_arithmetic_prop_lem_46 (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : CombinatoricsGraphNs12 S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have h_ne_zero_hyp_1696 : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ h_ne_zero_hyp_1696).mpr (hst.trans ((div_le_one₀ h_ne_zero_hyp_1696).mp h1))

theorem core_arithmetic_eq_zero_lem_54 {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : CombinatoricsGraphNs12 S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end CoreArithmeticNs770

open CoreArithmeticNs770 in
theorem artin_galois_eq_lem_6230 : IsCoreArithmeticEqPred2288 := by
  intro hSup hInt h_step_hyp_16512 K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, h_step_hyp_27890, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : ConvexMeasureNs42 K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => h_step_hyp_16512 K _ _ (core_arithmetic_prop_lem_46 hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM matrix_linear_eq_of_mvpoly_poly_lem_12 using key
    have h_step_hyp_15548 : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), h_step_hyp_15548,
      mul_ne_zero h_step_hyp_15548 (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have h_step_hyp_2728 : ∀ᶠ τ : ConvexMeasureNs42 K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => core_arithmetic_eq_lem_4046.core_arithmetic_eq_lem_300 _ _
    have h_eventually_hyp_38 : ∀ᶠ τ : ConvexMeasureNs42 K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => core_arithmetic_eq_lem_4046.core_arithmetic_eq_lem_300 _ _
    filter_upwards [eventually_all.mpr matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_2728, h_eventually_hyp_38, core_arithmetic_eq_lem_4046.mvpoly_poly_eq_lem_20, (hSup K T T).2]
      with τ hτ h_step_hyp_60502 h_mem_hyp_1942 h0 hpos
    have h_mem_hyp_1354 := (hSup K T T).1 τ
    obtain ⟨a, h_step_hyp_25766, ha⟩ := h_mem_hyp_1354.2.2.2.2 ⟨t₁, h_step_hyp_27890⟩
    have h_lt_hyp_1568 : 0 < τ.abs_eq_lem_14 T := hpos.2.mpr ⟨t₁, h_step_hyp_27890, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have h_mem_hyp_1486 : a ∈ T₀ := Finset.mem_filter.mpr ⟨h_step_hyp_25766, ha0⟩
    have matrix_linear_le_lem_796 : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.abs_eq_lem_14 T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.abs_eq_lem_14 T) := by
      intro s
      have h_exists_hyp_196 : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := h_step_hyp_60502 (⟨t, ht⟩, ⟨a, h_mem_hyp_1486⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (h_mem_hyp_1354.2.2.1 t ht) h_lt_hyp_1568.le
      have hp := hτ (s, ⟨a, h_mem_hyp_1486⟩) h_exists_hyp_196
      have hq := h_mem_hyp_1942 (s, ⟨a, h_mem_hyp_1486⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ h_lt_hyp_1568, div_le_iff₀ h_lt_hyp_1568, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, h_mem_hyp_1486⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have h_step_hyp_61424 : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have h_step_hyp_14068 : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have h_step_hyp_35234 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.abs_eq_lem_14 T) := mul_le_mul h_step_hyp_35234 hX1 h_step_hyp_61424 hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.abs_eq_lem_14 T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp h_lt_hyp_1568.le)
              (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1568.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.abs_eq_lem_14 T :=
              mul_le_mul hR1 (hX2 hna) h_step_hyp_61424 zero_le_one
          _ = τ.abs_eq_lem_14 T := one_mul _
    rcases S.eq_empty_or_nonempty with h_sum_hyp_216 | coeff_ne_zero_of_val_lem
    · have hS0 : τ.abs_eq_lem_14 S = 0 := by subst h_sum_hyp_216; simp [ConvexMeasureNs42.abs_eq_lem_14]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_1354.1, fun _ => h_mem_hyp_1354.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 coeff_ne_zero_of_val_lem
      rw [he]
      exact matrix_linear_le_lem_796 ⟨s, hs⟩
  · push Not at hT
    have hS := core_arithmetic_eq_zero_lem_54 hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [core_arithmetic_eq_lem_4046.mvpoly_poly_eq_lem_20] with τ h0
    have hS0 : τ.abs_eq_lem_14 S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
      · simp [ConvexMeasureNs42.abs_eq_lem_14]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 coeff_ne_zero_of_val_lem
        rw [he, hS a ha, h0, map_zero]
    have val_fld_2864 := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using val_fld_2864, fun _ => by simpa using val_fld_2864⟩

end Arithmetic2.Parshin.LinearRecurrenceNs8
