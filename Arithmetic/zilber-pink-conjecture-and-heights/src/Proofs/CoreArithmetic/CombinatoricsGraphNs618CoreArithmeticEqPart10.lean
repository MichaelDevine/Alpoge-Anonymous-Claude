module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpMem20
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart4
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart3
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLeZmodPart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart14
import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmetic3102
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart22
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLt
import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogLeZmod
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_20874 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : Fin 2 → X) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold core_arithmetic_prop_lem_1546
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, convex_measure_eq_lem_2852]
  have coeff_ne_zero_of_val_lem : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [convex_measure_eq_lem_5090]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_30 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.ConvexMeasureNs1206 sc q a) : ∃ J' : w.ConvexMeasureNs1206 sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : towerBound → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem core_arithmetic_prop_of_exp_prime_lem (cH cF m c : ℕ) (h_step_hyp_22828 : m = 20 * cF + 60)
    (h_step_hyp_53444 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (h_card_lt_hyp : ConvexMeasureNs326 c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (scheme_eq_lem_284 : TowerConstants g L) (iA artinGaloisDef_970 : ℕ) (hK : g.K ≤ 2 * L)
    (h_le_hyp_3356 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (h_eq_hyp_4546 : L ≤ iA) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K)
    (h_finite_hyp_210 : ∀ i, iA ≤ i → i < artinGaloisDef_970 → scheme_eq_lem_284.scheme_eq_lem_284 i = 1) (h_ne_zero_hyp_1426 : ∀ i, artinGaloisDef_970 ≤ i → scheme_eq_lem_284.scheme_eq_lem_284 i = 0) (h_le_hyp_7762 : scheme_eq_lem_284.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : scheme_eq_lem_284.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (h_step_hyp_14734 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (h_step_hyp_56120 : k * Real.log q₀ ≤ z) (h_eq_hyp_6356 : z ≤ sc.T)
    (sumDef_204 matrix_linear_exists_lem_1364 : ℕ) [NeZero sumDef_204] [NeZero matrix_linear_exists_lem_1364] (h_mem_hyp_18 : sumDef_204 = (q₀ : ℕ) ^ (n' + b)) (h_step_hyp_45578 : matrix_linear_exists_lem_1364 = (q₀ : ℕ) ^ k)
    (prod_prop_lem : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ matrix_linear_exists_lem_1364) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((matrix_linear_exists_lem_1364 : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log matrix_linear_exists_lem_1364 ≤ sc.T) ∧
    ((0 : ℝ) < matrix_linear_exists_lem_1364) ∧
    ((matrix_linear_exists_lem_1364 : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ matrix_linear_exists_lem_1364) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ ζ) ∧
    (ConvexMeasureNs1910 1 (g.sumDef_520 iA artinGaloisDef_970)) ∧
    (g.CoreArithmeticNs2604 (g.sumDef_520 iA artinGaloisDef_970)) ∧
    (∀ m μ, g.sumDef_520 iA artinGaloisDef_970 m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((sumDef_204 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ sumDef_204) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with h_step_hyp_60652
  set artin_galois_eq_lem_8148 : ℝ := (T ^ m)⁻¹ with h_step_hyp_53952
  set PolynomialRingsNs442 : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_step_hyp_59874
  have h_eq_hyp_5988 := h_card_lt_hyp
  obtain ⟨⟨he, h_step_hyp_38728⟩, h_abs_le_hyp_20, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_3202, h_le_hyp_9506, h_step_hyp_57014, h_step_hyp_14172, h_mem_hyp_2592⟩ := h_eq_hyp_5988
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [h_step_hyp_53444]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_le_hyp_7268 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have h_le_hyp_148 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (h_le_hyp_7268 ha)
  have matrix_eq_lem_588 : m ≤ c := h_le_hyp_148 (by omega)
  have h_le_hyp_14762 : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (h_le_hyp_7268 (by omega))
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_286 : T ≤ g.β * T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_2482 : g.β ≤ g.β * T := le_mul_of_one_le_right h_ne_zero_hyp_1696.le val_fld_5822
  have h_step_hyp_19836 : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ val_fld_5822 h
  have h_mvpoly_poly_eq_hyp_38 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have h_step_hyp_49234 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (h_step_hyp_19836 h).trans h_step_hyp_55652
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := sc.combinatorics_graph_le_lem_1604
  have h_log_le_hyp_338 : Real.log sc.Y ≤ T := sc.log_le_lem_88
  have h_log_le_hyp_372 : Real.log g.β ≤ T := log_le_lem_1038 hc1 h_card_lt_hyp
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_step_hyp_14776 : T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have hm1 : 1 ≤ m := by omega
  have h_le_hyp_2342 : 60 ≤ m := by omega
  have polynomial_rings_exists_lem_126 : 20 * cF + 60 ≤ m := by omega
  have h_lt_hyp_1408 : 0 < artin_galois_eq_lem_8148 := by simp only [h_step_hyp_53952]; positivity
  have hTm : T ≤ T ^ m := by simpa using h_step_hyp_19836 hm1
  have hee : sc.e ≤ artin_galois_eq_lem_8148 := he.trans (by simp only [h_step_hyp_53952]; exact inv_anti₀ (by positivity) (h_step_hyp_19836 matrix_eq_lem_588))
  have h_le_hyp_2396 : T ≤ PolynomialRingsNs442 := le_max_of_le_left h_step_hyp_14776
  have h_le_hyp_3652 : (1 : ℝ) ≤ PolynomialRingsNs442 := le_trans val_fld_5822 h_le_hyp_2396
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := sc.combinatorics_graph_le_lem_1878
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ T := sc.combinatorics_graph_le_lem_3096
  have h_eq_hyp_7066 : (matrix_linear_exists_lem_1364 : ℝ) = (q₀ : ℝ) ^ k := by rw [h_step_hyp_45578]; push_cast; ring
  have h_le_hyp_8398 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_log_le_hyp_174 : Real.log matrix_linear_exists_lem_1364 ≤ T := by
    rw [h_eq_hyp_7066, Real.log_pow]
    exact h_step_hyp_56120.trans h_eq_hyp_6356
  have h_lt_hyp_2300 : (0 : ℝ) < matrix_linear_exists_lem_1364 := by rw [h_eq_hyp_7066]; positivity
  have h_exp_le_hyp_60 : (matrix_linear_exists_lem_1364 : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log h_lt_hyp_2300]; exact Real.exp_le_exp.mpr h_log_le_hyp_174
  have h_step_hyp_32994 : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ h_le_hyp_11368 sc.core_arithmetic_le_lem_838
  have h_step_hyp_61986 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ matrix_linear_exists_lem_1364 := by
    intro a ha
    refine le_trans ?_ prod_prop_lem
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      h_mvpoly_poly_eq_hyp_38 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul h_step_hyp_32994 h1 (by positivity) (by positivity)
  have val_fld_5644 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 3
  have h_eq_hyp_6070 : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C h_le_hyp_1098 hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans val_fld_5644) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := h_step_hyp_19836 h_le_hyp_1098
  have h_step_hyp_23674 : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x h_le_hyp_1098 hC val_fld_5594 hx0 hx
    have h1 := h_eq_hyp_6070 h_le_hyp_1098 hC
    have h_prime_mem_hyp_6 : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ h_prime_mem_hyp_6.ne'
  have hTY : T ≤ sc.Y := h_le_hyp_286.trans ((by simpa using h_mvpoly_poly_eq_hyp_38 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (h_le_hyp_3202.trans h_le_hyp_11400))
  have h_log_le_hyp_1104 : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le val_fld_2864).mpr h_le_hyp_7728
  have h_le_hyp_2138 : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_log_le_hyp_1104.trans (Real.log_le_log val_fld_2864 hTY)) (by positivity)
      _ ≤ T := sc.log_le_fld_60
  have h_log_le_hyp_1056 : (g.K : ℝ) * g.η ≤ T := h_log_le_hyp_1104.trans ((Real.log_le_sub_one_of_pos val_fld_2864).trans (by linarith only [val_fld_2864]))
  have h_le_hyp_5600 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by omega)) (by positivity)
  have h_le_hyp_2944 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ val_fld_2864.le h_le_hyp_286 m
  have h_le_hyp_9950 : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_le_hyp_5600 cH
  have h_le_hyp_3564 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [h_step_hyp_53952, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have h_eq_hyp_2328 : m + 22 ≤ c := h_le_hyp_148 (by omega)
  have h_le_hyp_5538 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ val_fld_5822
  have h_le_hyp_14196 : (T ^ 22 * (PolynomialRingsNs442 * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [h_step_hyp_59874, max_eq_right h]
      have h_le_hyp_9476 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ val_fld_2864.le h_le_hyp_286 22
      have matrix_linear_eq_lem_5150 : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := h_le_hyp_7268 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := h_mvpoly_poly_eq_hyp_38 matrix_linear_eq_lem_5150
        _ ≤ sc.ω.Λ := h_le_hyp_9506
    · rw [h_step_hyp_59874, max_eq_left h]
      have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith only [h_step_hyp_14776, val_fld_5822]
      have h_ideal_eq_hyp_18 : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (h_step_hyp_19836 h_eq_hyp_2328))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 h_ne_zero_hyp_1506
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_le_hyp_6120 : (PolynomialRingsNs442 * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_le_hyp_14196
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h_le_hyp_5538) 20
  have h_cont_hyp_180 : g.β⁻¹ ≤ (artin_galois_eq_lem_8148 / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := h_step_hyp_49234 (h_le_hyp_148 (by omega))
    have h_lt_hyp_2108 : (artin_galois_eq_lem_8148 / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [h_step_hyp_53952]; field_simp; ring
    rw [h_lt_hyp_2108]; exact inv_anti₀ (by positivity) h
  have h_le_hyp_6288 : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact h_step_hyp_49234 h_le_hyp_14762
  have h_le_hyp_12522 : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := h_mvpoly_poly_eq_hyp_38 h_le_hyp_14762
  have h_step_hyp_21116 : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(h_step_hyp_14172 P hP).1, (h_step_hyp_14172 P hP).2.trans ?_⟩
    gcongr
  have h_step_hyp_28238 : ConvexMeasureNs1910 1 (g.sumDef_520 iA artinGaloisDef_970) := by
    rw [← g.convex_measure_eq_lem_6636 htA]
    refine WittSubspaceNs8.measurable_lt_lem_22 (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < artinGaloisDef_970 then 1 else 0) ≤ 1
    split_ifs <;> simp
  have h_step_hyp_59512 : g.CoreArithmeticNs2604 (g.sumDef_520 iA artinGaloisDef_970) := by rw [← g.convex_measure_eq_lem_6636 htA]; exact WittSubspaceNs8.convex_measure_le_lem_3280 _
  have h_eq_hyp_76 : ∀ m μ, g.sumDef_520 iA artinGaloisDef_970 m μ ≤ 1 := by rw [← g.convex_measure_eq_lem_6636 htA]; exact WittSubspaceNs8.convex_measure_le_lem_1214 _
  have h_le_hyp_10822 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using h_mvpoly_poly_eq_hyp_38 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [h_le_hyp_13692]) h_ne_zero_hyp_1696.le
      _ ≤ (g.β * T) ^ c := h1
  have h_le_hyp_2362 : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using h_step_hyp_19836 hc1
    linarith only [h1, h_le_hyp_13692]
  have h_le_hyp_12282 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left h_le_hyp_10822 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_step_hyp_14734
  have h_eq_hyp_3814 : (sumDef_204 : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [h_mem_hyp_18]; push_cast; ring
  have h_le_hyp_330 : 10 * g.β * sc.Y ≤ sumDef_204 := by
    rw [h_eq_hyp_3814]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ h_le_hyp_8398
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_le_hyp_12282
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * artin_galois_eq_lem_8148 with matrix_linear_eq_zero_lem_1192
  set G' : ℝ := 10 ^ 6 * T ^ 20 * PolynomialRingsNs442 with hG'
  have h_le_hyp_12366 : T ≤ T ^ 20 := by simpa using h_step_hyp_19836 (show 1 ≤ 20 by norm_num)
  have h_le_hyp_7812 : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * PolynomialRingsNs442 := by
      calc (1 : ℝ) ≤ PolynomialRingsNs442 := h_le_hyp_3652
        _ ≤ 10 ^ 6 * PolynomialRingsNs442 := le_mul_of_one_le_left (by linarith only [h_le_hyp_3652]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * PolynomialRingsNs442) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have h_le_hyp_2522 : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := h_step_hyp_19836 (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [h_le_hyp_13692]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have h_le_hyp_7958 : e' ≤ 1 / T ^ 20 := by
    rw [matrix_linear_eq_zero_lem_1192, h_step_hyp_53952, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h_le_hyp_2522]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := h_step_hyp_49234 (h_le_hyp_148 (by omega))
    have h4 : (artin_galois_eq_lem_8148 / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [h_step_hyp_53952]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (artin_galois_eq_lem_8148 / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [matrix_linear_eq_zero_lem_1192]; linarith only [h_lt_hyp_1408]
  have h_eq_hyp_8132 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_le_hyp_14196
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', matrix_linear_eq_zero_lem_1192, h_step_hyp_53952, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [h_le_hyp_13692]
    calc 10 ^ 6 * T ^ 20 * PolynomialRingsNs442 ≤ 120 * T ^ 2 * T ^ 20 * PolynomialRingsNs442 := by gcongr
      _ = T ^ 22 * (PolynomialRingsNs442 * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨h_le_hyp_13692, val_fld_5822, val_fld_2864, h_ne_zero_hyp_1696, hce, hc1, h_le_hyp_7268, h_le_hyp_148, matrix_eq_lem_588, h_le_hyp_14762, h_le_hyp_2972, hX1, h_le_hyp_286, h_le_hyp_2482, h_step_hyp_19836, h_mvpoly_poly_eq_hyp_38, h_step_hyp_49234, h_le_hyp_11400,
    h_log_le_hyp_338, h_log_le_hyp_372, he0, h_step_hyp_14776, hm1, h_le_hyp_2342, polynomial_rings_exists_lem_126, h_lt_hyp_1408, hTm, hee, h_le_hyp_2396, h_le_hyp_3652, h_step_hyp_11512, h_le_hyp_11368, h_le_hyp_8126, h_eq_hyp_7066, h_le_hyp_8398, h_log_le_hyp_174, h_lt_hyp_2300,
    h_exp_le_hyp_60, h_step_hyp_32994, h_step_hyp_61986, val_fld_5644, h_eq_hyp_6070, h_step_hyp_23674, hTY, h_log_le_hyp_1104, h_le_hyp_2138, h_log_le_hyp_1056, h_le_hyp_5600, h_le_hyp_2944, h_le_hyp_9950, h_le_hyp_3564, h_eq_hyp_2328, h_le_hyp_5538, h_le_hyp_14196,
    h_le_hyp_6120, h_cont_hyp_180, h_le_hyp_6288, h_le_hyp_12522, h_step_hyp_21116, h_step_hyp_28238, h_step_hyp_59512, h_eq_hyp_76, h_le_hyp_10822, h_le_hyp_2362, h_le_hyp_12282, h_eq_hyp_3814, h_le_hyp_330, h_le_hyp_12366, h_le_hyp_7812,
    h_le_hyp_2522, h_le_hyp_7958, hτ', h_eq_hyp_8132⟩

end AnalyticZeroFree
