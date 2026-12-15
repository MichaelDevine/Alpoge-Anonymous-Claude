module

public import Proofs.ArtinGalois.CoreArithmeticNs202CardLe346
public import Proofs.CoreArithmetic.CoreArithmeticNs202AbelianHeightsEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs202CombinatoricsGraphNe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs202AffineBij30

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries
open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_590 (hw : AnalyticZeroFree.Field.Quantitative.IsGaloisGaloisExistsPred L) (hh : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (hc : IsArtinGaloisExistsPred274 L)
    (hl : IsLogExistsPred38 L) : IsConvexMeasureExistsPred46 (AnalyticZeroFree.idealDiscrPrimeDef L) := by
  classical
  intro β h_ne_zero_hyp_1696 h_le_hyp_2972
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with h_step_hyp_16882
  have h_ne_zero_hyp_1110 : 0 < min β (1 / 100) := lt_min h_ne_zero_hyp_1696 (by norm_num)
  have h_lt_hyp_1938 : 0 < β₁ := by positivity
  have h_le_hyp_2862 : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [h_step_hyp_16882]; linarith
  have h_le_hyp_3808 : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [h_step_hyp_16882]; linarith
  obtain ⟨c₁, h_step_hyp_14334, hc₁, hcol⟩ := hc w₀ β₁ h_lt_hyp_1938 h_le_hyp_2862
  obtain ⟨K₀, h_step_hyp_42062, A, h_step_hyp_12836⟩ := CoreArithmeticNs202.log_le_lem_1330 L hl w₀ h_ne_zero_hyp_1696 h_le_hyp_2972
  set CoreArithmeticNs966 : ℝ := max h_step_hyp_14334 0 with h_step_hyp_55372
  set h_step_hyp_58208 : ℝ := max h_step_hyp_42062 0 with h_step_hyp_57414
  have h_compact_hyp_6 : 0 ≤ CoreArithmeticNs966 := le_max_right _ _
  have h_le_hyp_5206 : 0 ≤ h_step_hyp_58208 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, CoreArithmeticNs966 + 1, K₀, ?_⟩
  intro ε hε h_lt_hyp_2128 δ hδ MatrixLinearNs2180
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set galoisPrimeDef_2 : ℝ := 3 * |a'| + h₀ + 8 with h_step_hyp_15672
  obtain ⟨c₃, h_step_hyp_12836⟩ := h_step_hyp_12836 galoisPrimeDef_2
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with h_step_hyp_53444
  obtain ⟨c', h_le_hyp_3750⟩ := CoreArithmeticNs202.log_card_le_lem_22 L hh c
  obtain ⟨B, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := CoreArithmeticNs202.exp_le_lem_646 L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, h_step_hyp_12836⟩ := h_step_hyp_12836 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with h_step_hyp_16406
  set core_arithmetic_lt_lem_528 : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with h_step_hyp_51732
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have h_le_hyp_8782 : 0 ≤ core_arithmetic_lt_lem_528 := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_step_hyp_61688 : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_le_hyp_6716 : 45 ≤ c := by omega
  have h_le_hyp_9534 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_le_hyp_9020 : max c₂ c₃ ≤ c := by omega
  have e1 := CoreArithmeticNs202.log_le_lem_1192 hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := CoreArithmeticNs202.log_abs_le_lem_160 (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) h_ne_zero_hyp_1696 core_arithmetic_exists_lem_828 h_compact_hyp_6
    (by linarith [abs_nonneg a']) hh₀
  have matrix_linear_eq_lem_9940 := CoreArithmeticNs202.log_exp_le_of_tendsto_lem (A := A) (ε := ε) (δ := δ) (CoreArithmeticNs966 := CoreArithmeticNs966)
    (K := (1 + CoreArithmeticNs966) * (h_step_hyp_58208 + d ^ 2)) (d := d) (c := (c : ℝ)) hε h_lt_hyp_2128 hδ h_step_hyp_61688
  have matrix_linear_eq_lem_662 := CoreArithmeticNs202.log_exp_le_lem_6 (B := B) (c := c) (c' := c') (d := core_arithmetic_lt_lem_528) (by omega) h_le_hyp_8782
  obtain ⟨x, ⟨⟨⟨⟨hsx, core_arithmetic_exists_lem_630⟩, h_card_hyp_132⟩, h_step_hyp_47216⟩, absDef_164⟩, h_step_hyp_39710⟩ :=
    ((((matrix_linear_eq_of_mvpoly_poly_lem_12.and e1).and e2).and matrix_linear_eq_lem_9940).and matrix_linear_eq_lem_662).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp MatrixLinearNs2180))) |>.exists
  obtain ⟨w, sc, h, h_eq_hyp_604, h_step_hyp_20156, hex, h_step_hyp_2630, h_step_hyp_26740, h_eq_hyp_6446, h_closed_hyp_32, h_step_hyp_31558⟩ := hsx
  obtain ⟨hx1, h_step_hyp_9974, h_step_hyp_26062, h_step_hyp_34610, hK1, hKx⟩ := core_arithmetic_exists_lem_630
  obtain ⟨h_sum_hyp_8, h_log_abs_le_hyp_24, h_step_hyp_59736, h_step_hyp_24370, hceil, h_log_hyp_282⟩ := h_step_hyp_47216
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, h_step_hyp_43328, h_lt_hyp_792⟩ := absDef_164
  have hx0 : 0 < x := by linarith
  have h_le_hyp_9942 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_hyp_39710
  have h_le_hyp_7240 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_hyp_39710
  have h_exp_le_hyp_18 : Real.exp MatrixLinearNs2180 ≤ x := le_trans (le_max_right _ _) h_step_hyp_39710
  have h_log_lt_hyp_58 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with h_step_hyp_26958
  set η : ℝ := CoreArithmeticNs202.abelian_heights_eq_lem_2828 h₀ x with h_step_hyp_62146
  have h_le_hyp_2806 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have h_le_hyp_7728 : (K : ℝ) * η = Real.log x := by
    rw [h_step_hyp_62146, CoreArithmeticNs202.abelian_heights_eq_lem_2828, ← h_step_hyp_26958]
    field_simp
  have h_lt_hyp_1032 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [h_step_hyp_62146, CoreArithmeticNs202.abelian_heights_eq_lem_2828, ← h_step_hyp_26958]
    positivity
  have h_le_hyp_11098 : η ≤ β₁ / 2 := h_step_hyp_34610.trans (min_le_left _ _)
  have h_le_hyp_1548 : η ≤ 1 / 50 := h_step_hyp_34610.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, matrix_linear_eq_zero_lem_508⟩ := CoreArithmeticNs202.abs_ne_zero_lem_142 ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have h_eq_hyp_3116 : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with h_step_hyp_49004
  have h_step_hyp_43158 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [h_step_hyp_49004]; exact_mod_cast hm1)
  have h_le_hyp_11220 : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [h_step_hyp_49004]
      exact_mod_cast matrix_linear_eq_zero_lem_508
    linarith
  obtain ⟨h_step_hyp_480, val_fld_1900, h_step_hyp_51620, h_card_hyp_30, hsq⟩ := h_card_hyp_132 NF h_step_hyp_43158 h_le_hyp_11220
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  let g : CoreArithmeticNs2422 := ⟨h, η, K, infPlaceFinPlaceDiscrDef, h_lt_hyp_1032, h_le_hyp_1548⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with h_step_hyp_4582
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let h_step_hyp_21846 : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if h_step_hyp_21846 n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, h_step_hyp_21846 (nR n) := by
    intro n
    by_cases hn : h_step_hyp_21846 n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x h_le_hyp_9942 η h_step_hyp_9974 h_step_hyp_26062 (nR n) (hnR n).1 (hnR n).2
  choose MatrixLinearNs650 MatrixLinearNs2072 mvpoly_poly_eq_zero_of_prime_val_lem h_le_hyp_3210 hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / MatrixLinearNs650 n with h_step_hyp_55996
  have hy : ∀ n, Nonempty (Fin (MatrixLinearNs650 n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h_eq_hyp_3116]
    exact Nat.mul_div_le (2 ^ m) (MatrixLinearNs650 n)
  let abelianHeightsDef_598 : ∀ n, Fin (MatrixLinearNs650 n) → ℤ → ℕ := fun n t k => if h_step_hyp_21846 n then mvpoly_poly_eq_zero_of_prime_val_lem n t k else 0
  let h_step_hyp_5710 : ∀ n, Fin (MatrixLinearNs2072 n) → Bool → ℤ → ℕ := fun n t b k => if h_step_hyp_21846 n then h_le_hyp_3210 n t b k else 0
  let D : CoreArithmeticNs202.ArtinGaloisNs2992 (GaloisField 2 m) :=
    ⟨MatrixLinearNs650, MatrixLinearNs2072, Q, abelianHeightsDef_598, h_step_hyp_5710, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set h_step_hyp_10282 : ℕ := CoreArithmeticNs202.IsCombinatoricsGraphNeZeroPred4 β₁ η with h_step_hyp_32532
  have h_step_hyp_12182 : ∀ n, h_step_hyp_21846 n → nR n = n := fun n hn => if_pos hn
  have IsTensorLiouvillePropPred10 : (h_step_hyp_10282 : ℝ) * η < β₁ + η :=
    (CoreArithmeticNs202.combinatorics_graph_ne_zero_lem_282 h_lt_hyp_1938 h_lt_hyp_1032 ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have h_step_hyp_46810 : (h_step_hyp_10282 : ℝ) * η + η ≤ β := by linarith
  have h_step_hyp_3412 : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if h_step_hyp_21846 n then mvpoly_poly_eq_zero_of_prime_val_lem n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [h_step_hyp_12182 n hn] at this
    · exact Nat.zero_le _
  have h_le_hyp_12884 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if h_step_hyp_21846 n then h_le_hyp_3210 n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [h_step_hyp_12182 n hn] at this
    · exact Nat.zero_le _
  have h_ne_zero_hyp_736 : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282 := by
    intro n t k hk
    have hk' : mvpoly_poly_eq_zero_of_prime_val_lem n t k ≠ 0 ∧ h_step_hyp_21846 n := by
      by_cases hn : h_step_hyp_21846 n
      · exact ⟨by simpa [D, abelianHeightsDef_598, hn] using hk, hn⟩
      · exact absurd (by simp [D, abelianHeightsDef_598, hn]) hk
    exact (CoreArithmeticNs202.combinatorics_graph_ne_zero_lem_282 h_lt_hyp_1938 h_lt_hyp_1032 ((hP n).2.2.2.1 t)).1 k hk'.1
  have h_ne_zero_hyp_858 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282 := by
    intro n t b k hk
    have hk' : h_le_hyp_3210 n t b k ≠ 0 ∧ h_step_hyp_21846 n := by
      by_cases hn : h_step_hyp_21846 n
      · exact ⟨by simpa [D, h_step_hyp_5710, hn] using hk, hn⟩
      · exact absurd (by simp [D, h_step_hyp_5710, hn]) hk
    exact (CoreArithmeticNs202.combinatorics_graph_ne_zero_lem_282 h_lt_hyp_1938 h_lt_hyp_1032 ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have h_le_hyp_2544 : ∀ n, 2 * MatrixLinearNs650 n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (MatrixLinearNs650 n : ℝ) ≤ x ^ a' := by
      have : ((MatrixLinearNs650 n + MatrixLinearNs2072 n : ℕ) : ℝ) = MatrixLinearNs650 n + MatrixLinearNs2072 n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ MatrixLinearNs2072 n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * MatrixLinearNs650 n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := h_step_hyp_43158
      rw [h_step_hyp_49004] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have h_log_eq_hyp_6 : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_hyp_7150 : CoreArithmeticNs202.InjLogStruct D h_step_hyp_10282 K₀ η β :=
    ⟨h_lt_hyp_1032, h_step_hyp_3412, h_le_hyp_12884, h_ne_zero_hyp_736, h_ne_zero_hyp_858, by linarith, h_log_eq_hyp_6, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if h_step_hyp_21846 n then CoreArithmeticNs202.coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (CoreArithmeticNs202.injDef_18 D h_step_hyp_10282) D.ρ τ b n j
    else 0
  have val_fld_2864 : MatrixLinearNs2180 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos MatrixLinearNs2180) h_exp_le_hyp_18; rwa [Real.log_exp] at this
  refine ⟨Real.log x, val_fld_2864, η, h_lt_hyp_1032, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if h_step_hyp_21846 n then _ else 0) ∧ (if h_step_hyp_21846 n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact CoreArithmeticNs202.combinatorics_graph_le_lem_372 D h_step_hyp_10282 h_step_hyp_3412 τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if h_step_hyp_21846 n then _ else 0) = 0
    split_ifs with hn
    · refine CoreArithmeticNs202.combinatorics_graph_prop_lem_742 D h_step_hyp_10282 (fun n t k h => (h_ne_zero_hyp_736 n t k h).1) τ b n k ?_
      have h1 : ((h_step_hyp_10282 : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (h_step_hyp_10282 : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 h_lt_hyp_1032.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : h_step_hyp_21846 n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          CoreArithmeticNs202.coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (CoreArithmeticNs202.injDef_18 D h_step_hyp_10282) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have matrix_eq_zero_lem_168 : h_step_hyp_10282 ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (h_step_hyp_10282 : ℝ) ≤ β / η := by
        rw [le_div_iff₀ h_lt_hyp_1032]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, CoreArithmeticNs202.sum_mem_lem_2014 D h_lt_hyp_1032 n (fun t k h => h_ne_zero_hyp_736 n t k h) (hP n).1 _ matrix_eq_zero_lem_168 τ b]
    have h_sum_hyp_258 : c₁ * n ≤ sumDef_292 β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = mvpoly_poly_eq_zero_of_prime_val_lem n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [h_step_hyp_12182 n hn] at h1
    have h_ne_zero_hyp_738 : 2 ^ m ≤ 2 * (Q n * MatrixLinearNs650 n) := by
      have h1 : 2 ^ m < 2 ^ m / MatrixLinearNs650 n * MatrixLinearNs650 n + MatrixLinearNs650 n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / MatrixLinearNs650 n * MatrixLinearNs650 n)
      have h2 := h_le_hyp_2544 n
      generalize 2 ^ m / MatrixLinearNs650 n * MatrixLinearNs650 n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [h_eq_hyp_3116]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h_le_hyp_2694 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.MatrixLinearNs650 n : ℕ) : ℝ) := by exact_mod_cast h_ne_zero_hyp_738
    rw [hF]
    have h_le_hyp_1738 : (1 : ℝ) / 2 ≤ ((D.Q n * D.MatrixLinearNs650 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.MatrixLinearNs650 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * sumDef_292 β₁ η (D.g n) :=
        mul_le_mul h_le_hyp_1738 h_sum_hyp_258 (by positivity) (by positivity)
  · intro ι _ convexMeasureDef_462 num start hnum h_le_hyp_860 hdisj
    have h_eq_hyp_1544 : ∀ i, h_step_hyp_21846 (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : supp_subset_lem_56 η φ convexMeasureDef_462 num start = supp_subset_lem_56 η
        (CoreArithmeticNs202.coreArithmeticDef_276 (fun n => Fin (D.MatrixLinearNs650 n)) (CoreArithmeticNs202.injDef_18 D h_step_hyp_10282) D.ρ) convexMeasureDef_462 num start := by
      funext τ u
      unfold supp_subset_lem_56
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (h_eq_hyp_1544 i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le hx1.le
    have hs0 := h_closed_hyp_32 h le_rfl hhx
    have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have h_mem_hyp_1064 : sc.T = x ^ (c : ℝ) := by rw [h_step_hyp_20156, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have h_log_hyp_370 : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = core_arithmetic_lt_lem_528 := by
      rw [h_step_hyp_51732]
      exact congrArg (fun H : AnalyticZeroFree.Field.ConvexMeasureReductionNs L => ((Fintype.card H.D : ℕ) : ℝ)) h_eq_hyp_604
    have h_step_hyp_25076 : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [h_step_hyp_2630, hex, this]
    have h_le_hyp_3706 : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq h_step_hyp_25076
    have h_step_hyp_61520 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, ConvexMeasureNs1910 sc.n (a τ)) →
        (∀ τ, g.CoreArithmeticNs2604 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.PolynomialRingsNs1196 sc q a) := by
      intro a ha hon hle
      have h_abs_le_hyp_20 : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [h_mem_hyp_1064]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le h_le_hyp_9534)
      have h_exp_hyp_86 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [h_le_hyp_7728, Real.exp_log hx0, h_step_hyp_20156]
        exact hxc
      obtain ⟨hW, hG, h_mem_hyp_2884⟩ := h_step_hyp_31558 g le_rfl hhx h_abs_le_hyp_20 h_exp_hyp_86
      have hq := (h_lt_hyp_792 sc.Y h hs0.log_le_fld_68 infPlaceFinPlaceDiscrDef h_eq_hyp_6446)
      refine h_le_hyp_3750 w sc g (le_of_eq hex.symm) hW hG h_le_hyp_3706 h_mem_hyp_2884 a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, h_step_hyp_20156]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, h_step_hyp_25076, h_step_hyp_20156]
        exact_mod_cast hq.2
      · rw [hD, h_step_hyp_20156]
        exact_mod_cast h_step_hyp_43328
    have h_eq_hyp_2178 : ((h_step_hyp_10282 : ℕ) : ℤ) = artinGaloisDef_898 β₁ η := by
      rw [h_step_hyp_32532, CoreArithmeticNs202.IsCombinatoricsGraphNeZeroPred4]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg h_lt_hyp_1938.le h_lt_hyp_1032.le))
    have h_step_hyp_4562 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        GaloisStruct6 w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.MatrixLinearNs650 n) ⊕ Fin (D.MatrixLinearNs2072 n),
          w.PolynomialRingsNs1196 sc ((fun _ => q) ν)
            fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ')) h' η,
        ArtinGaloisNs408 w J (x ^ a')
          (h' * (∑ ν : Fin (D.MatrixLinearNs650 n) ⊕ Fin (D.MatrixLinearNs2072 n), ∑ τ' : L ≃ₐ[ℚ] L,
              AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ')) η n 0 h_step_hyp_10282) *
              Real.log q +
            D.MatrixLinearNs650 n * h' * n ^ 2 * (CoreArithmeticNs966 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : h_step_hyp_21846 n := ⟨hn1, hn2⟩
      have hgn : D.g n = mvpoly_poly_eq_zero_of_prime_val_lem n := by funext t k; exact if_pos hn
      have h_eq_hyp_3922 : D.g' n = h_le_hyp_3210 n := by funext t b k; exact if_pos hn
      rw [hgn, h_eq_hyp_3922]
      intro J
      have h_eq_hyp_2686 := (hP n).2.2.2.2.2.2 w h_eq_hyp_604 sc h'
        (CoreArithmeticNs202.artin_galois_prop_lem_2866 L (le_of_max_le_left h_le_hyp_9020) hx1.le hs') τ q polynomial_rings_eq_lem_774 norm_le_lem_540 J
      rw [h_step_hyp_12182 n hn] at h_eq_hyp_2686
      refine CoreArithmeticNs202.artin_galois_prop_lem_2490 L h_eq_hyp_2686 le_rfl ?_ le_rfl
      rw [h_eq_hyp_2178]
      have h_le_hyp_2900 : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _) hs'.prop_fld_1688
      have h_le_hyp_3954 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have h_card_le_hyp_258 : 0 ≤ Real.log n := Real.log_nonneg h_le_hyp_3954
      gcongr
      exact le_max_left _ _
    have h_step_hyp_44090 : x ^ (-galoisPrimeDef_2) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [h_step_hyp_15672]; linarith [abs_nonneg a'])).trans h_step_hyp_9974
    have h_eq_hyp_7138 := h_step_hyp_12836 x h_le_hyp_7240 η h_step_hyp_44090 h_le_hyp_1548 K h_le_hyp_7728 w h_eq_hyp_604 sc h
      (CoreArithmeticNs202.artin_galois_prop_lem_2866 L (le_of_max_le_right h_le_hyp_9020) hx1.le hs0) q polynomial_rings_eq_lem_774 norm_le_lem_540
    have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hs0.artin_galois_le_lem_1856.trans (by rw [h_step_hyp_20156]; exact h_log_hyp_370)
    have h_log_le_hyp_260 : w.artinGaloisDef_1328 ≤ Real.log x := by
      rcases le_or_gt w.artinGaloisDef_1328 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.artin_galois_le_lem_1856
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.prop_fld_1558
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_hyp_26740
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have h_log_hyp_326 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * CoreArithmeticNs966) / Real.sqrt x ≤ x ^ ε := by
      have val_fld_5644 : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega : 3 ≤ c)).trans hs0.prop_fld_1688
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos infPlaceFinPlaceDiscrDef hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left val_fld_5644 h_log_lt_hyp_58.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact CoreArithmeticNs202.artin_galois_prop_of_log_lem_2 L w sc g q D hx1 rfl rfl h_le_hyp_7728 h_step_hyp_7150 infPlaceFinPlaceDiscrDef hε hδ h_compact_hyp_6 h_le_hyp_5206 h_closed_hyp_32 h_step_hyp_61520 h_step_hyp_4562
      (fun ν β' _ _ _ _ core_arithmetic_eq_lem_17920 h1 h2 h3 st nm ψ h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 D' J matrix_eq_zero_lem_168 => by
        refine (h_eq_hyp_7138 ν β' core_arithmetic_eq_lem_17920 h1 h2 h3 st nm ψ h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 D' J matrix_eq_zero_lem_168).trans ?_
        have h_eq_hyp_32 : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h_step_hyp_48100 := mul_le_mul_of_nonneg_right (le_max_left h_step_hyp_42062 0) h_eq_hyp_32
        linarith)
      (fun n => ⟨(hP n).1, by rw [h_eq_hyp_3116]; exact h_le_hyp_2544 n⟩)
      (fun n => by show 2 ^ m / MatrixLinearNs650 n = _; rw [h_eq_hyp_3116])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      h_step_hyp_3412 h_step_hyp_46810 h_ne_zero_hyp_1696 le_rfl h_step_hyp_480 (by rw [h_eq_hyp_3116]; exact val_fld_1900) (by rw [h_eq_hyp_3116]; exact h_step_hyp_51620)
      (by rw [h_eq_hyp_3116, h_mem_hyp_1064]; exact h_card_hyp_30)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ MatrixLinearNs650 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (MatrixLinearNs2072 0) : (0 : ℝ) ≤ _)])
      prop_fld_2202 h_log_le_hyp_260 hΛ (by rw [h_mem_hyp_1064]; exact h_sum_hyp_8)
      (fun n hn => h_log_abs_le_hyp_24.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * CoreArithmeticNs966 * Real.log x ≤ δ / 2 * n :=
          h_step_hyp_59736.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * CoreArithmeticNs966 * Real.log x ^ 2 = (d * CoreArithmeticNs966 * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 h_log_lt_hyp_58.le
          _ = δ / 2 * Real.log x * n := by ring)
      h_step_hyp_24370 h_log_hyp_326 ι convexMeasureDef_462 num start h_eq_hyp_1544 h_le_hyp_860 hdisj

end ArtinDedekindLSeries
