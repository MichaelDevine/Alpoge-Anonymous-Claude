module

public import Proofs.ArtinGalois.ArtinGaloisNs276SubmoduleMatrixCard
public import Proofs.CoreArithmetic.ConvexMeasureIncNsCoreArithmeticLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs276

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem matrix_linear_eq_lem_886 (t : ℝ≥0) (x : h.W.M.F) : S.zmodZmodDef (t • x) = t • S.zmodZmodDef x := S.res.convex_measure_eq_lem_6320 t x

theorem artin_galois_le_lem_2544 (x : h.W.M.F) : norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) = norm_integral_eq_of_measurable_lem x := (S.res.convex_measure_eq_lem_1674 x).2

theorem artin_galois_le_lem_606 (x x' : h.W.M.F) : dist (S.zmodZmodDef x) (S.zmodZmodDef x') ≤ dist x x' := S.res.core_arithmetic_le_of_prime_lem_46 x x'

theorem artin_galois_le_lem_826 (x x' : h.W.M.F) :
    dist (S.zmodZmodDef (x ⊞₂ x')) (S.zmodZmodDef x ⊞₂ S.zmodZmodDef x') ^ 2 ≤ 2 * (tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef x') - tensorLiouvilleDef_126 x x') := by
  have := core_arithmetic_le_lem_1800 S.res x x'
  rwa [FilteredRingGrading.convex_measure_eq_lem_3122 (ConvexMeasureNs826.sum_mem_lem_2074.trans S.res.val_fld_6486), FilteredRingGrading.convex_measure_eq_lem_3122 (ConvexMeasureNs826.sum_mem_lem_2074.trans h.W.mass),
    (S.res.convex_measure_eq_lem_1674 x).1, (S.res.convex_measure_eq_lem_1674 x').1, sub_sub_sub_cancel_right] at this

theorem combinatorics_graph_le_lem_520 (x y : h.W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have := convex_measure_eq_lem_7224 x y 0 0
  rwa [convex_measure_eq_lem_2852] at this

theorem artin_galois_eq_lem_7134 {v : S.R.F} {g : convexMeasureDef_312} (core_arithmetic_eq_lem_15176 : g • v = v) (x : h.W.M.F) :
    tensorLiouvilleDef_126 v (S.zmodZmodDef (g • x)) = tensorLiouvilleDef_126 v (S.zmodZmodDef x) := by
  rw [convex_measure_eq_lem_1212 S, ← convex_measure_eq_lem_3466 g v (S.zmodZmodDef x), core_arithmetic_eq_lem_15176]

theorem artin_galois_prop_of_disjoint_lem_4 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_step_hyp_306 : (y, u) ∈ 𝒢) (h_le_hyp_5110 : ConvexMeasureConeNs14 y) {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') (h_step_hyp_15764 : ConvexMeasureConeNs26 I y)
    (h_le_hyp_11072 : ConvexMeasureConeNs26 I' z) (v : S.R.F) (h_eq_hyp_6924 : ConvexMeasureConeNs26 I' v) (hz : z.integrable_integral_eq_of_tendsto_lem = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_card_lt_hyp : 2 * N * (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z) ≤ ρ)
    (h_le_hyp_2508 : PolynomialRingsNs1660 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_norm_le_hyp_36 : PolynomialRingsNs1660 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    tensorLiouvilleDef_126 (S.zmodZmodDef (y ⊞₂ z)) v ≤ tensorLiouvilleDef_126 (S.zmodZmodDef z) v + norm_integral_eq_of_measurable_lem v * (norm_integral_eq_of_measurable_lem y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.artin_galois_eq_lem_1964
  obtain ⟨F⟩ := disjoint_exists_lem_62 hd h_step_hyp_15764
  set o := γ / (4 * N * ρ) with h_step_hyp_53020
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have h_step_hyp_21172 : 0 ≤ norm_integral_eq_of_measurable_lem z := dist_nonneg
  have abs_sum_le_lem_246 : 0 ≤ norm_integral_eq_of_measurable_lem v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) h_card_lt_hyp
  have ho : 0 ≤ o := by positivity
  have h_step_hyp_23720 : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [h_step_hyp_53020, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have h_lt_hyp_1766 : N * norm_integral_eq_of_measurable_lem y ≤ ρ / 2 := by nlinarith [mul_nonneg val_fld_4070.le h_step_hyp_21172]
  have hzρ : N * norm_integral_eq_of_measurable_lem z ≤ ρ / 2 := by nlinarith [mul_nonneg val_fld_4070.le hy0]
  have h_step_hyp_45532 : ConvexMeasurePermNs h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 h_step_hyp_21172]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have h_step_hyp_37310 : PolynomialRingsNs1660 h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := h_norm_le_hyp_36
    exact ⟨z₀, h1.mono hr, h2⟩
  have h_mem_hyp_3346 : ∀ n : ℕ, norm_integral_eq_of_measurable_lem (F.P n) ≤ n * norm_integral_eq_of_measurable_lem y := by
    intro n
    induction n with
    | zero => simp [CoreArithmeticNs822.artin_galois_eq_zero_lem_536, norm_integral_eq_of_measurable_lem]
    | succ n ih =>
      rw [CoreArithmeticNs822.artin_galois_eq_lem_10510]
      calc norm_integral_eq_of_measurable_lem (F.P n ⊞₂ F.c n) ≤ norm_integral_eq_of_measurable_lem (F.P n) + norm_integral_eq_of_measurable_lem (F.c n) := combinatorics_graph_le_lem_520 _ _
        _ ≤ n * norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem y := by rw [F.artin_galois_mem_lem_714]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * norm_integral_eq_of_measurable_lem y := by push_cast; ring
  have h_eq_hyp_8354 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro n t
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, (F.abs_mem_lem_258 h_le_hyp_5110 n).1.integrable_integral_eq_of_tendsto_lem, hz]; simp
  have h_step_hyp_47216 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → ConvexMeasurePermNs h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨h_eq_hyp_8354 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc norm_integral_eq_of_measurable_lem (F.P n ⊞₂ t • z) ≤ norm_integral_eq_of_measurable_lem (F.P n) + norm_integral_eq_of_measurable_lem (t • z) := combinatorics_graph_le_lem_520 _ _
      _ ≤ n * norm_integral_eq_of_measurable_lem y + t * norm_integral_eq_of_measurable_lem z := by rw [convex_measure_eq_lem_6884]; linarith [h_mem_hyp_3346 n]
      _ ≤ N * norm_integral_eq_of_measurable_lem y + N * norm_integral_eq_of_measurable_lem z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht h_step_hyp_21172]
      _ ≤ ρ := by linarith
  have h_step_hyp_2774 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      tensorLiouvilleDef_126 (S.zmodZmodDef (F.P n ⊞₂ t • z)) (S.zmodZmodDef z) ≤ t * norm_integral_eq_of_measurable_lem z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [CoreArithmeticNs822.artin_galois_eq_zero_lem_536, artin_galois_eq_lem_1818, matrix_linear_eq_lem_886, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, artin_galois_le_lem_2544]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel h_le_hyp_5110 h_le_hyp_11072 n t]
      have hap : CoreArithmeticNs1634 h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_eq_lem_34 n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.abs_eq_zero_fld n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.artin_galois_eq_lem_9828 h_le_hyp_5110 h_le_hyp_11072 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact h_le_hyp_11072.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_step_hyp_306) (F.P n ⊞₂ t • z) z
        (h_step_hyp_47216 n t (by omega) ht) h_step_hyp_45532 hap o ho h_step_hyp_37310
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h_eq_hyp_1326 : ∀ n : ℕ, 1 ≤ n → n < N →
      tensorLiouvilleDef_126 (S.zmodZmodDef (F.s z n)) (S.zmodZmodDef (F.a z n)) ≤ n * (norm_integral_eq_of_measurable_lem z ^ 2 + ε) := by
    intro n hn1 hnN
    have core_arithmetic_le_lem_1142 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have h_step_hyp_57186 : ConvexMeasurePermNs h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, FilteredRingGrading.integral_le_lem_12]; unfold CoreArithmeticNs822.s; rw [h_eq_hyp_8354]; simp
      · rw [hm, convex_measure_eq_lem_6884]
        unfold CoreArithmeticNs822.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * norm_integral_eq_of_measurable_lem y + n * norm_integral_eq_of_measurable_lem z) := by
              gcongr
              calc _ ≤ norm_integral_eq_of_measurable_lem (F.P n) + norm_integral_eq_of_measurable_lem ((n : ℝ≥0) • z) := combinatorics_graph_le_lem_520 _ _
                _ ≤ _ := by rw [convex_measure_eq_lem_6884]; push_cast; linarith [h_mem_hyp_3346 n]
          _ = norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have h_step_hyp_18856 : PolynomialRingsNs1660 h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.artin_galois_prop_lem_1726 h_le_hyp_2508 h_norm_le_hyp_36 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : CoreArithmeticNs1634 h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_eq_lem_34 n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.abs_eq_zero_fld n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact h_le_hyp_11072.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (closed_disjoint_abs_exists_lem _).1.smul _ _ (F.artin_galois_eq_lem_9828 h_le_hyp_5110 h_le_hyp_11072 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_step_hyp_306) z m h_step_hyp_45532 h_step_hyp_57186 hap (2 * o) (by positivity) h_step_hyp_18856
    have h2 := h_step_hyp_2774 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, matrix_linear_eq_lem_886, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 (S.zmodZmodDef z)] at h1
    change tensorLiouvilleDef_126 (S.zmodZmodDef (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.zmodZmodDef z) ≤ _ at h2
    unfold CoreArithmeticNs822.a CoreArithmeticNs822.s
    rw [convex_measure_eq_lem_500]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold CoreArithmeticNs822.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * tensorLiouvilleDef_126 (S.zmodZmodDef (F.c n ⊞₂ z)) (S.zmodZmodDef (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ norm_integral_eq_of_measurable_lem z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * tensorLiouvilleDef_126 (S.zmodZmodDef (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.zmodZmodDef z) ≤ norm_integral_eq_of_measurable_lem z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * norm_integral_eq_of_measurable_lem z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc tensorLiouvilleDef_126 (S.zmodZmodDef (F.c n ⊞₂ z)) (S.zmodZmodDef (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * tensorLiouvilleDef_126 (S.zmodZmodDef (F.c n ⊞₂ z)) (S.zmodZmodDef (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (norm_integral_eq_of_measurable_lem z ^ 2 + ε) := by gcongr
  set linear_recurrence_eq_lem_96 := tensorLiouvilleDef_126 v (S.zmodZmodDef (y ⊞₂ z)) with core_arithmetic_eq_zero_lem_46
  have matrix_eq_lem_2288 : ∀ n : ℕ, tensorLiouvilleDef_126 v (S.zmodZmodDef (F.a z n)) = linear_recurrence_eq_lem_96 := by
    intro n
    rw [F.artin_galois_eq_lem_1032 h_le_hyp_11072 n, artin_galois_eq_lem_7134 S (F.polynomial_rings_exists_lem h_eq_hyp_6924 n)]
  set κ := norm_integral_eq_of_measurable_lem v * √(ε / 2) with hκ
  have h_le_hyp_5262 : 0 ≤ κ := by positivity
  have mvpoly_poly_supp_mem_lem_114 : ∀ (q : ℝ≥0) (x : h.W.M.F), tensorLiouvilleDef_126 v (S.zmodZmodDef (q • x)) = q * tensorLiouvilleDef_126 v (S.zmodZmodDef x) := by
    intro q x
    rw [matrix_linear_eq_lem_886, convex_measure_eq_lem_5064]
  have core_arithmetic_exists_lem_630 : ∀ n : ℕ, 1 ≤ n → n < N →
      tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) + linear_recurrence_eq_lem_96 - (n + 1) * κ ≤ tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have polynomial_rings_eq_lem_774 : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have polynomial_rings_eq_lem_1442 : 0 ≤ (q : ℝ) := q.2
    have h_le_hyp_8176 : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.artin_galois_eq_lem_5620 h_le_hyp_5110 h_le_hyp_11072 n, convex_measure_eq_lem_5054]
    have hD : dist (S.zmodZmodDef (q • F.s z n ⊞₂ q • F.a z n)) (S.zmodZmodDef (q • F.s z n) ⊞₂ S.zmodZmodDef (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := artin_galois_le_lem_826 S (q • F.s z n) (q • F.a z n)
      rw [matrix_linear_eq_lem_886, matrix_linear_eq_lem_886, convex_measure_le_lem_1476, convex_measure_le_lem_1476, F.artin_galois_eq_lem_1082 h_le_hyp_5110 h_le_hyp_11072 n] at h1
      have h2 := h_eq_hyp_1326 n hn1 hnN
      rw [matrix_linear_eq_lem_886 S q (F.s z n), matrix_linear_eq_lem_886 S q (F.a z n)]
      have h3 : dist (S.zmodZmodDef (q • F.s z n ⊞₂ q • F.a z n)) (q • S.zmodZmodDef (F.s z n) ⊞₂ q • S.zmodZmodDef (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * tensorLiouvilleDef_126 (S.zmodZmodDef (F.s z n)) (S.zmodZmodDef (F.a z n)) - q * q * (n * norm_integral_eq_of_measurable_lem z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (norm_integral_eq_of_measurable_lem z ^ 2 + ε)) - q * q * (n * norm_integral_eq_of_measurable_lem z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : tensorLiouvilleDef_126 v (S.zmodZmodDef (q • F.s z n) ⊞₂ S.zmodZmodDef (q • F.a z n)) - κ ≤ tensorLiouvilleDef_126 v (S.zmodZmodDef (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (abs_le_lem_896 v (S.zmodZmodDef (q • F.s z n ⊞₂ q • F.a z n))
        (S.zmodZmodDef (q • F.s z n) ⊞₂ S.zmodZmodDef (q • F.a z n)))
      have h2 : norm_integral_eq_of_measurable_lem v * dist (S.zmodZmodDef (q • F.s z n ⊞₂ q • F.a z n)) (S.zmodZmodDef (q • F.s z n) ⊞₂ S.zmodZmodDef (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD abs_sum_le_lem_246
      linarith [h1.1]
    have hB := convex_measure_le_lem_3684 v (S.zmodZmodDef (q • F.s z n)) (S.zmodZmodDef (q • F.a z n))
    rw [mvpoly_poly_supp_mem_lem_114, mvpoly_poly_supp_mem_lem_114, matrix_eq_lem_2288] at hB
    rw [mvpoly_poly_supp_mem_lem_114] at hA
    have H : (q : ℝ) * tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) + q * linear_recurrence_eq_lem_96 - κ ≤ q * tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z (n + 1)))) = tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), polynomial_rings_eq_lem_774, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) + q * linear_recurrence_eq_lem_96 - κ) =
        tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) + linear_recurrence_eq_lem_96 - (n + 1) * κ := by
      linear_combination (tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) + linear_recurrence_eq_lem_96) * polynomial_rings_eq_lem_774
    linarith
  have h_finrank_le_hyp_142 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * linear_recurrence_eq_lem_96 - (n : ℝ) ^ 2 * κ ≤ tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.artin_galois_le_lem_368 z, matrix_eq_lem_2288]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := core_arithmetic_exists_lem_630 n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) h_le_hyp_5262
      push_cast
      nlinarith
  have h_step_hyp_60142 := h_finrank_le_hyp_142 N hN le_rfl
  have h_ne_zero_hyp_1684 : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_le_hyp_11796 : (N : ℝ) ≠ 0 := val_fld_4070.ne'
  set core_arithmetic_mem_lem_184 := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have h_le_hyp_13008 : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_1684, one_smul]
  have hdist : dist core_arithmetic_mem_lem_184 z ≤ norm_integral_eq_of_measurable_lem y / √N := le_of_eq <| by
    have e := F.artin_galois_eq_lem_10428 h_le_hyp_5110 h_le_hyp_11072 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * norm_integral_eq_of_measurable_lem y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist core_arithmetic_mem_lem_184 z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [h_le_hyp_13008]
      _ = (N : ℝ)⁻¹ * (√N * norm_integral_eq_of_measurable_lem y) := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, e2]; simp
      _ = √N / N * norm_integral_eq_of_measurable_lem y := by ring
      _ = norm_integral_eq_of_measurable_lem y / √N := by rw [Real.sqrt_div_self']; ring
  have mvpoly_poly_ideal_exists_lem_42 : tensorLiouvilleDef_126 v (S.zmodZmodDef core_arithmetic_mem_lem_184) ≤ tensorLiouvilleDef_126 v (S.zmodZmodDef z) + norm_integral_eq_of_measurable_lem v * (norm_integral_eq_of_measurable_lem y / √N) := by
    have h1 := convex_measure_le_lem_66 v (S.zmodZmodDef core_arithmetic_mem_lem_184) (S.zmodZmodDef z)
    have h2 : norm_integral_eq_of_measurable_lem v * dist (S.zmodZmodDef core_arithmetic_mem_lem_184) (S.zmodZmodDef z) ≤ norm_integral_eq_of_measurable_lem v * (norm_integral_eq_of_measurable_lem y / √N) :=
      mul_le_mul_of_nonneg_left ((artin_galois_le_lem_606 S core_arithmetic_mem_lem_184 z).trans hdist) abs_sum_le_lem_246
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : linear_recurrence_eq_lem_96 - N * κ ≤ tensorLiouvilleDef_126 v (S.zmodZmodDef core_arithmetic_mem_lem_184) := by
    rw [hmN, mvpoly_poly_supp_mem_lem_114]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc linear_recurrence_eq_lem_96 - N * κ = (N : ℝ)⁻¹ * (N * linear_recurrence_eq_lem_96 - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * tensorLiouvilleDef_126 v (S.zmodZmodDef (F.s z N)) := by gcongr
  have h_le_hyp_3310 : N * κ ≤ norm_integral_eq_of_measurable_lem v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (norm_integral_eq_of_measurable_lem v * √(ε / 2)) ≤ N * (norm_integral_eq_of_measurable_lem v * (4 * √(N * γ))) := by gcongr
      _ = norm_integral_eq_of_measurable_lem v * (4 * N * √(N * γ)) := by ring
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (S.zmodZmodDef z)]
  linarith

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302
