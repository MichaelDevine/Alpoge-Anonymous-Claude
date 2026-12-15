module

public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1920

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_3720 {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (artin_galois_eq_lem_782 : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu artin_galois_eq_lem_782

theorem core_arithmetic_le_lem_4248 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.CoreArithmeticNs198 Y ζ) (hζ : ζ ≤ ζ') : ω.CoreArithmeticNs198 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem combinatorics_graph_le_lem_1604 (sc : CoreArithmeticNs3364) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2

theorem exp_le_lem_246 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem exp_le_lem_442 (hS : IsExpGaloisExistsPred) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : CoreArithmeticNs3364, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ ConvexMeasureNs326 cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.ConvexMeasureNs1206 sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := log_card_le_of_galois_lem hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_le_hyp_2026 : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_le_hyp_12760 : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_eq_hyp_1426 : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_le_hyp_11060 : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_step_hyp_2816 : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have norm_le_lem_26 : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR h_cont_hyp_150 => ?_⟩
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, hfl, h_step_hyp_14172, h_mem_hyp_2592⟩ := hR
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_11400 := combinatorics_graph_le_lem_1604 sc
  have h_exp_le_hyp_126 : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans h_le_hyp_11400
  have h_le_hyp_11368 : 1 ≤ sc.Y := (one_le_pow₀ h_le_hyp_5008).trans h_exp_le_hyp_126
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_step_hyp_32994 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos h_mem_hyp_2608 _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.log_le_fld_60
  have h_diff_on_diff_hyp_14 : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ h_le_hyp_11368 (by have := sc.core_arithmetic_le_lem_838; omega)).trans h_step_hyp_32994
  have h_le_hyp_6860 : sc.T ≤ sc.T ^ N := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_12406 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ val_fld_5822 h_le_hyp_2026
  have h_mem_hyp_1064 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972) _
  have h_le_hyp_13206 : sc.T ^ N ≤ sc.G := h_le_hyp_12406.trans (h_mem_hyp_1064.trans h_cont_hyp_150)
  have h_lt_hyp_80 : 0 < sc.T ^ N := pow_pos val_fld_2864 N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos h_lt_hyp_80 cF)
  have h_le_hyp_62 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ h_lt_hyp_80 (le_self_pow₀ (one_le_pow₀ val_fld_5822) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hcM)
  have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_12760)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) h_ideal_eq_hyp_18 4)
  have h_eq_hyp_8132 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
    refine le_trans ?_ sc.prop_fld_1558
    exact pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 he0.le) (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 hee) 20
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60.trans h_le_hyp_6860,
      artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846.trans h_le_hyp_6860, polynomial_rings_le_lem_1844 := h_le_hyp_13206, polynomial_rings_lt_lem_40 := he0, tot_deg_le_lem_36 := h_le_hyp_62, core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244,
      prop_fld_2020 := hτ', prop_fld_1558 := h_eq_hyp_8132 }
  have val_fld_6406 : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have h_le_hyp_1080 : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ val_fld_5822 (by omega)
  have h_step_hyp_58846 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine core_arithmetic_le_lem_4248 h_step_hyp_14172 (inv_anti₀ (pow_pos (pow_pos val_fld_2864 _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, h_mem_hyp_2884⟩, hK.trans h_le_hyp_6860, h_le_hyp_7728.trans h_le_hyp_6860, ?_, ?_, ?_, hfl, ?_, h_mem_hyp_2592⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [val_fld_6406]
      exact (pow_le_pow_right₀ val_fld_5822 hcM).trans h_step_hyp_55652
    · exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hN1 hcM).trans hlo
    · exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hN1 hcM).trans hΛ
    · show sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [val_fld_6406, ← pow_one (sc.T ^ (N * cF))]
      exact h_step_hyp_58846 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have h_le_hyp_7894 : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hN1 h_eq_hyp_1426).trans h_exp_le_hyp_126
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) h_le_hyp_7894 _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ h_le_hyp_11368 (by have := sc.core_arithmetic_le_lem_838; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) h_step_hyp_32994 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul h_step_hyp_32994 hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have h_le_hyp_1730 : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) val_fld_5822) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ h_le_hyp_5008 norm_le_lem_26
        _ ≤ Real.exp sc.T := h_exp_le_hyp_126.trans h_diff_on_diff_hyp_14
    have h_step_hyp_9710 := exp_le_lem_246 (by linarith) h_le_hyp_1730
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.artin_galois_le_lem_1846]
    have h_step_hyp_4904 : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 h_step_hyp_9710 (by linarith) h_step_hyp_4904) le_rfl h_step_hyp_4904 (mul_nonneg h_step_hyp_4904 h_step_hyp_4904)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst h_eq_hyp_7156 hle h_step_hyp_20778 h_log_le_hyp_132
    have hW : ArtinGaloisNs1314 cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans h_le_hyp_1080, h_le_hyp_7728.trans h_le_hyp_1080, ?_, ?_, ?_, hfl, ?_, h_mem_hyp_2592⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ val_fld_5822 h_le_hyp_11060).trans h_step_hyp_55652
      · exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hM1 h_le_hyp_11060).trans hlo
      · exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hM1 h_le_hyp_11060).trans hΛ
      · exact h_step_hyp_58846 cH h_le_hyp_11060
    have h_mem_hyp_1618 : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hM1 h_le_hyp_11060).trans h_cont_hyp_150
    have h_step_hyp_10044 : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have h_le_hyp_14606 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
      have h_le_hyp_7270 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
      have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
        _ ≤ sc.e / sc.T := pow_le_of_le_one h_le_hyp_14606 (h_le_hyp_7270.trans he1) (by norm_num)
        _ ≤ sc.e := h_le_hyp_7270
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_11060)
    have prod_prop_lem : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (convex_measure_le_lem_3720 h_le_hyp_2972 val_fld_5822 hM1 h_step_hyp_2816).trans (h_exp_le_hyp_126.trans h_diff_on_diff_hyp_14)
      have hx := exp_le_lem_246 (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul h_step_hyp_32994 hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := h_step_hyp_20778
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine h_log_le_hyp_132.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.artin_galois_le_lem_1846]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ val_fld_5822 hN
    have h_step_hyp_26376 : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ val_fld_5822 hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [val_fld_6406]
    exact hH w sc' g (sc.T ^ (N * cF)) h_step_hyp_26376 hinv hW h_mem_hyp_1618 h_step_hyp_10044 h_mem_hyp_2884 a Q₂ hst h_eq_hyp_7156 hle prod_prop_lem hQ

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1920
