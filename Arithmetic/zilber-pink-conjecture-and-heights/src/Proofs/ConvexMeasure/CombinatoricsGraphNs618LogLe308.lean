module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExists22

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}

theorem log_le_lem_308 {S T n ComplexAnalyticNs18 : ℝ} (hS : 100 ≤ S) (val_fld_2864 : 0 ≤ T) (hT : T ≤ S ^ 2) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ S)
    (hBs : ComplexAnalyticNs18 ≤ n * S) :
    S ≤ S ^ 7 ∧ T + 1 ≤ S ^ 7 ∧ ComplexAnalyticNs18 + n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have diff_on_diff_exists_lem_8 : Real.log S ≤ S := by
    have := Real.log_le_sub_one_of_pos hS0
    linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ S ^ 2 := by gcongr
  have h3 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ S ^ 3 := by gcongr
  have h4 : S ^ 2 ≤ S ^ 4 := by
    have e : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    rw [e]
    nlinarith
  have h1 : S ≤ S ^ 2 := by nlinarith
  have h7 : 10 ^ 6 * S ^ 4 ≤ S ^ 7 := by
    have e : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have core_arithmetic_exists_lem_630 : n * (7 * 10 ^ 4 * (T + 2) * Real.log S) ≤ S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) := by
    apply mul_le_mul hn _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h_log_le_hyp_998) hS0.le
    exact mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h_step_hyp_13956 : ComplexAnalyticNs18 ≤ S ^ 2 := by
    calc ComplexAnalyticNs18 ≤ n * S := hBs
      _ ≤ S * S := mul_le_mul_of_nonneg_right hn hS0.le
      _ = S ^ 2 := by ring
  have matrix_linear_eq_lem_5150 : S * (7 * 10 ^ 4 * (S ^ 2 + 2) * S) = 7 * 10 ^ 4 * S ^ 4 + 14 * 10 ^ 4 * S ^ 2 := by ring
  rw [matrix_linear_eq_lem_5150] at core_arithmetic_exists_lem_630
  refine ⟨by linarith, by linarith, by linarith⟩

theorem sum_le_of_prime_lem_34 (P : Nat.Primes) : dist (A.primeDef_126 P 0) 0 ≤ 0 := by
  show norm_integral_eq_of_measurable_lem (A.primeDef_126 P 0) ≤ 0
  rw [MatrixLinearNs110.convex_measure_eq_lem_3584, convex_measure_iff_lem_362]

theorem sum_exists_lem_98 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S) (h_le_hyp_2556 : N * δ ≤ 1)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hT : ∑ i ∈ Finset.range N, R i ≤ T) (val_fld_6406 : T ≤ S ^ 2) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ j ≤ N, ∃ w, IsRat d w (∑ i ∈ Finset.range j, R i + j * δ)
        (∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
      dist w (MatrixLinearNs370.abs_eq_zero_lem_246 u j) ≤ j * δ ∧
      ω.ConvexMeasureNs2124 (j * δ) fun P => dist (A.primeDef_126 P w) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) j) ≤ j * δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 ≤ δ := le_trans (by positivity) hδ
  have h_step_hyp_14068 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  have val_fld_2864 : 0 ≤ T := le_trans (Finset.sum_nonneg fun i hi => h_step_hyp_14068 i (Finset.mem_range.1 hi)) hT
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.mvpoly_poly_eq_lem_20 hA
    · simp [MatrixLinearNs370.abs_eq_zero_lem_246]
    · simpa [MatrixLinearNs370.abs_eq_zero_lem_246] using
        ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun P => dist (A.primeDef_126 P 0) 0 ≤ 0) fun P _ => sum_le_of_prime_lem_34 P
  | succ j ih =>
    intro hj
    obtain ⟨w, hw, hd, hm⟩ := ih (by omega)
    have h_le_hyp_8252 : j < N := by omega
    have h_mem_hyp_3684 : (j : ℝ) ≤ S := le_trans (by exact_mod_cast h_le_hyp_8252.le) hN
    have h_lt_hyp_1978 : (j : ℝ) * δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ j).trans hj) prop_fld_1244) h_le_hyp_2556
    have hsub : ∑ i ∈ Finset.range (j + 1), R i ≤ T :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i hi _ => h_step_hyp_14068 i (Finset.mem_range.1 hi)) hT
    rw [Finset.sum_range_succ] at hsub
    have h_eq_hyp_5536 := h_step_hyp_14068 j h_le_hyp_8252
    have hBs : ∑ i ∈ Finset.range j, B i ≤ j * S := by
      have := Finset.sum_le_sum fun i (hi : i ∈ Finset.range j) => hB i ((Finset.mem_range.1 hi).trans h_le_hyp_8252)
      simpa using this
    obtain ⟨val_fld_6544, val_fld_5822, h_nat_deg_eq_hyp_30⟩ := log_le_lem_308 hS val_fld_2864 val_fld_6406 (Nat.cast_nonneg j) h_mem_hyp_3684 hBs
    have h_step_hyp_1454 : 0 ≤ ∑ i ∈ Finset.range j, R i :=
      Finset.sum_nonneg fun i hi => h_step_hyp_14068 i ((Finset.mem_range.1 hi).trans h_le_hyp_8252)
    obtain ⟨w', hw', hd', hm'⟩ := log_exists_lem_22 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := ∑ i ∈ Finset.range j, R i + j * δ) (R' := R j)
      (B := ∑ i ∈ Finset.range j, B i + j * (7 * 10 ^ 4 * (T + 2) * Real.log S)) (B' := B j)
      (by linarith) (by linarith [hR j h_le_hyp_8252]) h_nat_deg_eq_hyp_30 (by linarith [hB j h_le_hyp_8252]) (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ)
      hw (hu j h_le_hyp_8252)
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; push_cast; linarith
    · rw [Finset.sum_range_succ, Real.log_pow]; push_cast
      have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : ∑ i ∈ Finset.range j, R i + j * δ + R j + 1 ≤ T + 2 := by linarith
      have : 10 ^ 4 * (∑ i ∈ Finset.range j, R i + j * δ + R j + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (MatrixLinearNs370.abs_eq_zero_lem_246 u (j + 1)) ≤ dist w' (w ⊞₂ u j) + dist (w ⊞₂ u j) (MatrixLinearNs370.abs_eq_zero_lem_246 u j ⊞₂ u j) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist w (MatrixLinearNs370.abs_eq_zero_lem_246 u j) + dist (u j) (u j)) := add_le_add hd' (convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith
    · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hm hm') (by push_cast; linarith) ?_
      intro P _ hP
      calc dist (A.primeDef_126 P w') (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) (j + 1))
          ≤ dist (A.primeDef_126 P w') (A.primeDef_126 P w ⊞₂ A.primeDef_126 P (u j)) +
            dist (A.primeDef_126 P w ⊞₂ A.primeDef_126 P (u j)) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) j ⊞₂ A.primeDef_126 P (u j)) :=
            dist_triangle _ _ _
        _ ≤ δ + (dist (A.primeDef_126 P w) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) j) +
            dist (A.primeDef_126 P (u j)) (A.primeDef_126 P (u j))) := add_le_add hP.2.1 (convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ ((j + 1 : ℕ) : ℝ) * δ := by push_cast; simp only [dist_self]; linarith [hP.1]

theorem log_exists_lem_44 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ T : ℝ} (hS : 100 ≤ S)
    (hδ : 1 / S ^ 7 ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} {u : σ → A.M.F} {R B : σ → ℝ} (val_fld_6406 : T ≤ S ^ 2)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∀ l : List σ, (l.length : ℝ) ≤ S → (l.length : ℝ) * δ ≤ 1 →
      (∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S) → (l.map R).sum ≤ T →
      ∃ w, IsRat d w ((l.map R).sum + l.length * δ)
          ((l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S)) ∧
        dist w ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * δ ∧
        ω.ConvexMeasureNs2124 (l.length * δ) fun P =>
          dist (A.primeDef_126 P w) ((l.map fun i => A.primeDef_126 P (u i)).foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 ≤ δ := le_trans (by positivity) hδ
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.mvpoly_poly_eq_lem_20 hA
    · simp
    · simpa using
        ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun P => dist (A.primeDef_126 P 0) 0 ≤ 0) fun P _ => sum_le_of_prime_lem_34 P
  | cons a l ih =>
    intro hlen h_log_le_hyp_408 hl hsum
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.foldr_cons] at hlen h_log_le_hyp_408 hsum ⊢
    push_cast at hlen h_log_le_hyp_408 ⊢
    obtain ⟨hua, h_eq_hyp_5188, h_step_hyp_42998⟩ := hl a (List.mem_cons_self ..)
    have h_le_hyp_1470 : 0 ≤ R a := hua.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
    have hl' : ∀ i ∈ l, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have h_le_hyp_13474 : (l.length : ℝ) ≤ S := by linarith
    have h_le_hyp_3536 : (l.length : ℝ) * δ ≤ 1 := by nlinarith
    obtain ⟨w, hw, hd, hm⟩ := ih h_le_hyp_13474 h_le_hyp_3536 hl' (by linarith)
    have h_le_hyp_11524 : 0 ≤ (l.map R).sum := List.sum_nonneg fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (hl' i hi).1.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
    have val_fld_2864 : 0 ≤ T := by linarith
    have hBs : (l.map B).sum ≤ l.length * S := by
      have := List.sum_le_card_nsmul (l.map B) S fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact (hl' i hi).2.2
      simpa using this
    obtain ⟨val_fld_6544, val_fld_5822, h_nat_deg_eq_hyp_30⟩ := log_le_lem_308 hS val_fld_2864 val_fld_6406 (Nat.cast_nonneg _) h_le_hyp_13474 hBs
    have h_le_hyp_8792 : 0 ≤ (l.map R).sum + l.length * δ := hw.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
    obtain ⟨w', hw', hd', hm'⟩ := log_exists_lem_22 hA ω (S := S ^ 7) (δ := δ) (by linarith) hδ hδ₁
      (R := R a) (R' := (l.map R).sum + l.length * δ) (B := B a)
      (B' := (l.map B).sum + l.length * (7 * 10 ^ 4 * (T + 2) * Real.log S))
      (by linarith) (by nlinarith) (by linarith) h_nat_deg_eq_hyp_30
      (by calc (S ^ 7) ^ 10 = S ^ 70 := by ring
          _ ≤ ω.Λ := hΛ) hua hw
    refine ⟨w', hw'.mono ?_ ?_, ?_, ?_⟩
    · linarith
    · rw [Real.log_pow]; push_cast
      have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hX : R a + ((l.map R).sum + l.length * δ) + 1 ≤ T + 2 := by nlinarith
      have : 10 ^ 4 * (R a + ((l.map R).sum + l.length * δ) + 1) * (7 * Real.log S) ≤
          7 * 10 ^ 4 * (T + 2) * Real.log S := by nlinarith
      linarith
    · calc dist w' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist w' (u a ⊞₂ w) + dist (u a ⊞₂ w) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (u a) (u a) + dist w ((l.map u).foldr (· ⊞₂ ·) 0)) := add_le_add hd' (convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith
    · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω hm hm') (by linarith) ?_
      intro P _ hP
      calc dist (A.primeDef_126 P w') (A.primeDef_126 P (u a) ⊞₂ (l.map fun i => A.primeDef_126 P (u i)).foldr (· ⊞₂ ·) 0)
          ≤ dist (A.primeDef_126 P w') (A.primeDef_126 P (u a) ⊞₂ A.primeDef_126 P w) +
            dist (A.primeDef_126 P (u a) ⊞₂ A.primeDef_126 P w)
              (A.primeDef_126 P (u a) ⊞₂ (l.map fun i => A.primeDef_126 P (u i)).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ δ + (dist (A.primeDef_126 P (u a)) (A.primeDef_126 P (u a)) +
            dist (A.primeDef_126 P w) ((l.map fun i => A.primeDef_126 P (u i)).foldr (· ⊞₂ ·) 0)) :=
            add_le_add hP.2.1 (convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ (l.length + 1) * δ := by simp only [dist_self]; linarith [hP.1]

theorem log_sum_exists_lem (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℕ → ℝ} (hu : ∀ i < N, IsRat d (u i) (R i) (B i)) (hR : ∀ i < N, R i ≤ S)
    (hB : ∀ i < N, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ Finset.range N, R i + δ)
        (∑ i ∈ Finset.range N, B i + 2 * 10 ^ 5 * N * (∑ i ∈ Finset.range N, R i + 1) * Real.log S) ∧
      dist w (MatrixLinearNs370.abs_eq_zero_lem_246 u N) ≤ δ ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (A.primeDef_126 P w) (MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_hyp_14068 : ∀ i < N, 0 ≤ R i := fun i hi => (hu i hi).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  have hTS : ∑ i ∈ Finset.range N, R i ≤ S ^ 2 := by
    calc ∑ i ∈ Finset.range N, R i ≤ ∑ _i ∈ Finset.range N, S :=
          Finset.sum_le_sum fun i hi => hR i (Finset.mem_range.1 hi)
      _ = N * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hN hS0.le
      _ = S ^ 2 := by ring
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_hyp_7288 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  rcases Nat.eq_zero_or_pos N with val_fld_4070 | val_fld_4070
  · subst val_fld_4070
    refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by simp; linarith) (by simp), by simp [MatrixLinearNs370.abs_eq_zero_lem_246]; linarith, ?_⟩
    exact ConvexMeasureNs10.ConvexMeasureNs2124.mono ω
      (ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun P => dist (A.primeDef_126 P 0) 0 ≤ 0) fun P _ => sum_le_of_prime_lem_34 P) prop_fld_1244.le
      fun P _ h => show dist (A.primeDef_126 P 0) 0 ≤ δ by linarith
  · have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast val_fld_4070
    have h_step_hyp_44218 : 1 / S ^ 7 ≤ δ / N := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 :=   h_step_hyp_7288
        _ = (1 / S) / S := by ring
        _ ≤ δ / N := div_le_div₀ prop_fld_1244.le hδ h_le_hyp_1950 hN
    have h_le_hyp_8838 : δ / N ≤ 1 := le_trans (div_le_self prop_fld_1244.le (Nat.one_le_cast.2 val_fld_4070)) hδ₁
    have h_le_hyp_2556 : (N : ℝ) * (δ / N) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := sum_exists_lem_98 hA ω hS h_step_hyp_44218 h_le_hyp_8838 hN (by rw [h_le_hyp_2556]; exact hδ₁) hu hR hB
      le_rfl hTS hΛ N le_rfl
    rw [h_le_hyp_2556] at hd hm
    refine ⟨w, hw.mono (by rw [h_le_hyp_2556]) ?_, hd, hm⟩
    have h_step_hyp_1454 : 0 ≤ ∑ i ∈ Finset.range N, R i := Finset.sum_nonneg fun i hi => h_step_hyp_14068 i (Finset.mem_range.1 hi)
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ Finset.range N, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ Finset.range N, R i + 1) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_le_hyp_1950.le h_log_le_hyp_998)
    nlinarith

theorem log_card_sum_exists_lem (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {σ : Type} (s : Finset σ)
    (hs : (s.card : ℝ) ≤ S) {u : σ → A.M.F} {R B : σ → ℝ} (hu : ∀ i ∈ s, IsRat d (u i) (R i) (B i))
    (hR : ∀ i ∈ s, R i ≤ S) (hB : ∀ i ∈ s, B i ≤ S) (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (∑ i ∈ s, R i + δ) (∑ i ∈ s, B i + 2 * 10 ^ 5 * s.card * (∑ i ∈ s, R i + 1) * Real.log S) ∧
      dist w (core_arithmetic_prop_lem_1546 s u) ≤ δ ∧ ω.ConvexMeasureNs2124 δ fun P => dist (A.primeDef_126 P w) (core_arithmetic_prop_lem_1546 s fun i => A.primeDef_126 P (u i)) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_hyp_14068 : ∀ i ∈ s, 0 ≤ R i := fun i hi => (hu i hi).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  have hTS : ∑ i ∈ s, R i ≤ S ^ 2 := by
    calc ∑ i ∈ s, R i ≤ ∑ _i ∈ s, S := Finset.sum_le_sum hR
      _ = s.card * S := by simp
      _ ≤ S * S := mul_le_mul_of_nonneg_right hs hS0.le
      _ = S ^ 2 := by ring
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_hyp_7288 : 1 / S ^ 7 ≤ 1 / S ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hl : ∀ i ∈ s.toList, IsRat d (u i) (R i) (B i) ∧ R i ≤ S ∧ B i ≤ S := fun i hi => by
    rw [Finset.mem_toList] at hi
    exact ⟨hu i hi, hR i hi, hB i hi⟩
  have h_lt_hyp_96 : (s.toList.map R).sum = ∑ i ∈ s, R i := Finset.sum_map_toList s R
  have hsB : (s.toList.map B).sum = ∑ i ∈ s, B i := Finset.sum_map_toList s B
  have hlen : s.toList.length = s.card := Finset.length_toList s
  rcases Nat.eq_zero_or_pos s.card with hc0 | hc0
  · have artin_galois_eq_lem_7136 : s = ∅ := Finset.card_eq_zero.1 hc0
    subst artin_galois_eq_lem_7136
    refine ⟨0, (IsRat.mvpoly_poly_eq_lem_20 hA).mono (by simp; linarith) (by simp), by simp [MatrixLinearNs370.core_arithmetic_prop_lem_1546]; linarith, ?_⟩
    exact ConvexMeasureNs10.ConvexMeasureNs2124.mono ω
      (ConvexMeasureNs10.matrix_linear_eq_lem_1110 ω (Q := fun P => dist (A.primeDef_126 P 0) 0 ≤ 0) fun P _ => sum_le_of_prime_lem_34 P) prop_fld_1244.le
      fun P _ h => by simpa [MatrixLinearNs370.core_arithmetic_prop_lem_1546] using h.trans prop_fld_1244.le
  · have h_le_hyp_1950 : (0 : ℝ) < s.card := by exact_mod_cast hc0
    have h_step_hyp_44218 : 1 / S ^ 7 ≤ δ / s.card := by
      calc 1 / S ^ 7 ≤ 1 / S ^ 2 := h_step_hyp_7288
        _ = (1 / S) / S := by ring
        _ ≤ δ / s.card := div_le_div₀ prop_fld_1244.le hδ h_le_hyp_1950 hs
    have h_le_hyp_8838 : δ / s.card ≤ 1 := le_trans (div_le_self prop_fld_1244.le (Nat.one_le_cast.2 hc0)) hδ₁
    have h_le_hyp_2556 : (s.card : ℝ) * (δ / s.card) = δ := by field_simp
    obtain ⟨w, hw, hd, hm⟩ := log_exists_lem_44      hA ω (u := u) (R := R) (B := B) hS h_step_hyp_44218 h_le_hyp_8838 hTS hΛ s.toList
      (by rw [hlen]; exact hs) (by rw [hlen, h_le_hyp_2556]; exact hδ₁) hl (by rw [h_lt_hyp_96])
    rw [hlen, h_le_hyp_2556, h_lt_hyp_96, hsB] at hw
    rw [hlen, h_le_hyp_2556] at hd hm
    refine ⟨w, hw.mono le_rfl ?_, hd, hm⟩
    have h_step_hyp_1454 : 0 ≤ ∑ i ∈ s, R i := Finset.sum_nonneg h_step_hyp_14068
    have h1 : 7 * 10 ^ 4 * (∑ i ∈ s, R i + 2) ≤ 2 * 10 ^ 5 * (∑ i ∈ s, R i + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h_le_hyp_1950.le h_log_le_hyp_998)
    nlinarith

theorem log_exists_lem_4 (hA : d.IsLogLePred30 2000) (ω : ConvexMeasureNs10) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {N : ℕ} (hN₀ : 0 < N) (hN : (N : ℝ) ≤ S)
    {u : ℕ → A.M.F} {R B : ℝ} (hu : ∀ i < N, IsRat d (u i) R B) (hR : R ≤ S) (hB : B ≤ S)
    (hΛ : S ^ 70 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 2 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧ dist w (MatrixLinearNs370.convexMeasureDef_132 u N) ≤ δ ∧
      ω.ConvexMeasureNs2124 δ fun P => dist (A.primeDef_126 P w) (MatrixLinearNs370.convexMeasureDef_132 (fun i => A.primeDef_126 P (u i)) N) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN₀
  have h_step_hyp_14068 : 0 ≤ R := (hu 0 hN₀).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  obtain ⟨w, hw, hd, hm⟩ := log_sum_exists_lem hA ω (R := fun _ => R) (B := fun _ => B) hS hδ hδ₁ hN hu
    (fun _ _ => hR) (fun _ _ => hB) hΛ
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  set c : ℝ≥0 := (N : ℝ≥0)⁻¹ with hc
  have hcR : (c : ℝ) = (N : ℝ)⁻¹ := by rw [hc, NNReal.coe_inv, NNReal.coe_natCast]
  have hc1 : (c : ℝ) ≤ 1 := by rw [hcR]; exact inv_le_one_of_one_le₀ hN1
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨c • w, (hw.smul hA c).mono ?_ ?_, ?_, ?_⟩
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * R + δ) = R + δ / N := by field_simp
    rw [this]
    linarith [div_le_self prop_fld_1244.le hN1]
  · rw [hcR]
    have : (N : ℝ)⁻¹ * (N * B + 2 * 10 ^ 5 * N * (N * R + 1) * Real.log S) =
        B + 2 * 10 ^ 5 * (N * R + 1) * Real.log S := by field_simp
    rw [this]
    have h1 : (N : ℝ) * R + 1 ≤ N * (R + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5 * Real.log S)
    nlinarith
  · show dist (c • w) (c • MatrixLinearNs370.abs_eq_zero_lem_246 u N) ≤ δ
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    nlinarith [dist_nonneg (x := w) (y := MatrixLinearNs370.abs_eq_zero_lem_246 u N)]
  · refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm le_rfl fun P _ hP => ?_
    show dist (A.primeDef_126 P (c • w)) (c • MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) N) ≤ δ
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    nlinarith [dist_nonneg (x := A.primeDef_126 P w) (y := MatrixLinearNs370.abs_eq_zero_lem_246 (fun i => A.primeDef_126 P (u i)) N)]

end AnalyticZeroFree
