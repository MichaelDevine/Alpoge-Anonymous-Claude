module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart2
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Proofs.ConvexMeasure.ConvexMeasureNs350ConvexMeasureLt

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinDedekindLSeries

open ConvexMeasureNs350

variable {G : Type*} [Group G] [Fintype G]

def IsWittSubspaceLtPred2 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def logDef_52 (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def convexMeasureDef_162 (η' L : ℝ) : ℕ := ⌈L / (η' * logDef_52 η')⌉₊ + 1

def IsConvexMeasureLePred58 (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) = i then IsWittSubspaceLtPred2 η' L n F τ u else 0

private theorem convex_measure_le_lem_3756 {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    IsWittSubspaceLtPred2 η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [IsWittSubspaceLtPred2, convex_measure_lt_lem_104 hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem convex_measure_le_lem_3752 (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ IsWittSubspaceLtPred2 η' L n F τ u := by
  simp only [IsWittSubspaceLtPred2]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem convex_measure_eq_zero_lem_352 (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : IsWittSubspaceLtPred2 η' L n F τ u ≤ n := by
  simp only [IsWittSubspaceLtPred2]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem convex_measure_eq_zero_lem_818 (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : IsWittSubspaceLtPred2 η' L n F τ u = 0 := by
  simp only [IsWittSubspaceLtPred2]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := combinatorics_graph_le_lem_466 hη u
  rcases hu with hu | hu <;> linarith

theorem convex_measure_exists_lem_140 (hη : 0 < η') (τ : G) : IsConvexMeasureExistsPred66 η' (IsWittSubspaceLtPred2 η' L n F τ) := by
  intro u
  simp only [IsWittSubspaceLtPred2, convex_measure_le_lem_60 hη]

theorem convex_measure_eq_lem_3540 (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (h_eq_hyp_7876 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, IsWittSubspaceLtPred2 η' L n F τ u = m := by
  simp only [IsWittSubspaceLtPred2]
  split_ifs
  · obtain ⟨m1, hm1⟩ := h_eq_hyp_7876 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨log_sum_prod_exists_lem, matrix_linear_eq_zero_lem_508⟩ := h_eq_hyp_7876 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (log_sum_prod_exists_lem : ℝ) ≤ n := by rw [← matrix_linear_eq_zero_lem_508]; exact hFn τ _
    have hmax : max m1 log_sum_prod_exists_lem ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 log_sum_prod_exists_lem, ?_⟩
    rw [hm1, matrix_linear_eq_zero_lem_508, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem convex_measure_le_lem_2140 (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (h_step_hyp_47498 : ∀ τ, IsConvexMeasureExistsPred66 η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + IsWittSubspaceLtPred2 η' L n F τ (u + L) ≤ n := by
  simp only [IsWittSubspaceLtPred2]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := combinatorics_graph_le_lem_466 hη (u + L)
    have hs := convex_measure_eq_lem_1512 hη (h_step_hyp_47498 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem integral_le_lem_46 (hη : 0 < η') (hl : 0 ≤ l) (h_step_hyp_45838 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_hyp_47498 : ∀ τ, IsConvexMeasureExistsPred66 η' (F τ))
    (matrix_eq_zero_lem_168 : ∀ τ, abs_le_lem_2052 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, IsWittSubspaceLtPred2 η' L n F τ u := by
  have h_mem_hyp_3202 := matrix_eq_zero_lem_168 τ
  unfold abs_le_lem_2052 at h_mem_hyp_3202
  obtain ⟨LinearRecurrenceNs82, h_le_hyp_7938⟩ : ∃ LinearRecurrenceNs82 : Finset ℤ, LinearRecurrenceNs82 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_le_hyp_7938] at h_mem_hyp_3202
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (LinearRecurrenceNs82.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ LinearRecurrenceNs82.card + 2 := by
      rw [h_step_hyp_21066]
      exact card_prod_le_lem_42 _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have h_eq_hyp_1120 : Measurable (F τ) := measurable_eq_lem_166 (h_step_hyp_47498 τ)
  have h_integrable_hyp_170 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    integrable_prop_of_measurable_abs_lem_10 (h_eq_hyp_1120.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    integrable_prop_of_measurable_abs_lem_10 (measurable_eq_lem_166 (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [convex_measure_le_lem_60 hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have tensorLiouvilleDef_126 : IntervalIntegrable (IsWittSubspaceLtPred2 η' L n F τ) MeasureTheory.volume L (2 * L) :=
    integrable_prop_of_measurable_abs_lem_10 (measurable_eq_lem_166 (convex_measure_exists_lem_140 hη τ)) n
      (fun u => by rw [abs_of_nonneg (convex_measure_le_lem_3752 hFn τ u)]; exact convex_measure_eq_zero_lem_352 hF0 τ u) _ _
  have matrix_linear_exists_lem_288 : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ IsWittSubspaceLtPred2 η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), convex_measure_le_lem_3752 (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [h_step_hyp_21066] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, prop_fld_1940⟩ := hk
      obtain ⟨c1, c2⟩ := combinatorics_graph_le_lem_466 hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨h_mem_hyp_2600, core_arithmetic_eq_lem_20892⟩ := convex_measure_le_lem_960 hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra coeff_ne_zero_of_val_lem
        refine prop_fld_1940 (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [h_le_hyp_7938]
        exact convex_measure_ne_lem_14 hη hFs τ (convex_measure_ne_lem_120 hη (h_step_hyp_47498 τ) L _ coeff_ne_zero_of_val_lem)
      simp only [IsWittSubspaceLtPred2]
      rw [if_pos ⟨h_mem_hyp_2600, core_arithmetic_eq_lem_20892⟩]
      rcases convex_measure_eq_lem_1512 hη (h_step_hyp_47498 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have h_step_hyp_62116 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have h_step_hyp_62116 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub h_integrable_hyp_170).sub (ib.const_mul (n : ℝ))) tensorLiouvilleDef_126 matrix_linear_exists_lem_288
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub h_integrable_hyp_170) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const h_integrable_hyp_170, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    integral_eq_of_abs_lem (h_step_hyp_47498 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) h_step_hyp_45838
  have h_integral_eq_hyp := card_integral_le_lem_4 hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left h_integral_eq_hyp hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem integral_prop_of_card_sum_lem (hη : 0 < η') (hl : 0 ≤ l) (h_step_hyp_45838 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_hyp_47498 : ∀ τ, IsConvexMeasureExistsPred66 η' (F τ))
    (matrix_eq_zero_lem_168 : ∀ τ, abs_le_lem_2052 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - mass_2 l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, IsWittSubspaceLtPred2 η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    integral_le_lem_46 hη hl h_step_hyp_45838 hF0 hFn hFs h_step_hyp_47498 matrix_eq_zero_lem_168 τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold mass_2
  linarith

theorem convex_measure_le_lem_2792 (hη : 0 < η') (hl : 0 ≤ l) (h_step_hyp_45838 : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (h_step_hyp_47498 : ∀ τ, IsConvexMeasureExistsPred66 η' (F τ)) (matrix_eq_zero_lem_168 : ∀ τ, abs_le_lem_2052 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    abs_le_lem_2052 η' (IsWittSubspaceLtPred2 η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have h_mem_hyp_3202 := matrix_eq_zero_lem_168 τ
  unfold abs_le_lem_2052 at h_mem_hyp_3202 ⊢
  obtain ⟨LinearRecurrenceNs82, h_le_hyp_7938⟩ : ∃ LinearRecurrenceNs82 : Finset ℤ, LinearRecurrenceNs82 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_le_hyp_7938] at h_mem_hyp_3202
  refine (Finset.card_le_card (t := LinearRecurrenceNs82.image (· - ⌊-L / η'⌋) ∪ LinearRecurrenceNs82.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := convex_measure_le_lem_3756 (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [convex_measure_le_lem_3756 hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := convex_measure_ne_lem_120 hη (h_step_hyp_47498 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [h_le_hyp_7938]; exact convex_measure_ne_lem_14 hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [h_le_hyp_7938]; exact convex_measure_ne_lem_14 hη hFs τ (convex_measure_ne_lem_120 hη (h_step_hyp_47498 τ) L k hAB), by ring⟩)
    · have := convex_measure_eq_lem_3626 hη h1 h2
      right; right; omega
    · have := convex_measure_eq_lem_6034 hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (LinearRecurrenceNs82.image (· - ⌊-L / η'⌋) ∪ LinearRecurrenceNs82.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (LinearRecurrenceNs82.image (· - ⌊-L / η'⌋)) (LinearRecurrenceNs82.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := LinearRecurrenceNs82) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := LinearRecurrenceNs82) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem log_le_lem_882 {η' : ℝ} (hη : 0 < η') (h_le_hyp_6070 : η' ≤ 1 / 10) :
    0 < logDef_52 η' ∧ η' * logDef_52 η' ≤ Real.log 2 := by
  have diff_on_diff_exists_lem_8 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (logDef_52 η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (logDef_52 η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem convex_measure_le_lem_2990 {η' L : ℝ} (hη : 0 < η') (h_le_hyp_6070 : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (convexMeasureDef_162 η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := log_le_lem_882 hη h_le_hyp_6070
  have diff_on_diff_exists_lem_8 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (logDef_52 η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_mem_hyp_86 : (59 : ℝ) / 100 ≤ η' * logDef_52 η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * logDef_52 η'))
  have hq : L / (η' * logDef_52 η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) h_mem_hyp_86
  unfold convexMeasureDef_162
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section IsMonoLtPred

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem sum_mem_lem_1676 (hη : 0 < η') (h_le_hyp_6070 : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (convexMeasureDef_162 η' L), IsConvexMeasureLePred58 η' L n F i τ u = IsWittSubspaceLtPred2 η' L n F τ u := by
  by_cases hp : IsWittSubspaceLtPred2 η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold IsConvexMeasureLePred58
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := log_le_lem_882 hη h_le_hyp_6070
    have core_arithmetic_prop_lem_2620 : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [IsWittSubspaceLtPred2]; rw [if_neg hc])
    have h_step_hyp_59616 : (0 : ℤ) < (logDef_52 η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (logDef_52 η' : ℝ) := by exact_mod_cast hW
    have h_eq_hyp_9468 : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 core_arithmetic_prop_lem_2620.1)
    have polynomial_rings_eq_lem_1442 : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) := Int.ediv_nonneg (by omega) h_step_hyp_59616.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logDef_52 η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_step_hyp_59616.ne'
    have hqW : (logDef_52 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (logDef_52 η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have h_eq_hyp_8490 : (logDef_52 η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 core_arithmetic_prop_lem_2620.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have h_step_hyp_56714 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * logDef_52 η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ)).toNat ∈ Finset.range (convexMeasureDef_162 η' L) := by
      rw [Finset.mem_range]
      unfold convexMeasureDef_162
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * logDef_52 η')⌉₊ := by
        have core_arithmetic_eq_lem_23628 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg polynomial_rings_eq_lem_1442
        rw [core_arithmetic_eq_lem_23628]
        exact h_step_hyp_56714.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ)).toNat ≤ ⌈L / (η' * logDef_52 η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold IsConvexMeasureLePred58
      rw [if_pos ⟨h_eq_hyp_9468, (Int.toNat_of_nonneg polynomial_rings_eq_lem_1442).symm⟩]
    · intro i _ hi
      unfold IsConvexMeasureLePred58
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem convex_measure_eq_zero_lem_90 (hη : 0 < η') (i : ℕ) (τ : G) : IsConvexMeasureExistsPred66 η' (IsConvexMeasureLePred58 η' L n F i τ) := by
  intro u
  simp only [IsConvexMeasureLePred58, IsWittSubspaceLtPred2, convex_measure_le_lem_60 hη]

theorem convex_measure_eq_zero_lem_402 (hη : 0 < η') (h_le_hyp_6070 : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * logDef_52 η') * η' ∨ (⌈L / η'⌉ + (i + 1) * logDef_52 η') * η' ≤ u) :
    IsConvexMeasureLePred58 η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := log_le_lem_882 hη h_le_hyp_6070
  unfold IsConvexMeasureLePred58
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have h_step_hyp_59616 : (0 : ℤ) < (logDef_52 η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (logDef_52 η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_step_hyp_59616.ne'
  have matrix_linear_eq_lem_9940 := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) h_step_hyp_59616
  rw [h2] at e1
  have hm : (logDef_52 η' : ℤ) * (i : ℤ) = (i : ℤ) * (logDef_52 η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (logDef_52 η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (logDef_52 η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (logDef_52 η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (logDef_52 η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := combinatorics_graph_le_lem_466 hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem convex_measure_eq_zero_lem_682 {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    IsConvexMeasureLePred58 η' L n F i τ u = 0 ∨ IsConvexMeasureLePred58 η' L n F i' τ u = 0 := by
  unfold IsConvexMeasureLePred58
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (logDef_52 η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end IsMonoLtPred

end ArtinDedekindLSeries
