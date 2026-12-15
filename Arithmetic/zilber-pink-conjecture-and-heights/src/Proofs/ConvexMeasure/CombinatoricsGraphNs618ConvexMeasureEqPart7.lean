module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_30 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (hb : ConvexMeasureNs1910 n b) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (w.cone_2 P n a E) (w.cone_2 P n b E) = Cone.matrixMatrixDef_4 P n a b := by
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos h7, dif_pos h7, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  exact Cone.convex_measure_eq_lem_6076 (w.sys P h7) ha hb hE

theorem convex_measure_eq_lem_5566 {p : ℕ} (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : core_arithmetic_prop_lem_2 p γ = γ := by
  funext μ
  unfold core_arithmetic_prop_lem_2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂zmodDef_38 p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold zmodDef_38
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.zmod_prop_of_prime_lem_20 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : towerBound → ZMod ((P : ℕ) ^ sc.n), ConvexMeasureNs634 (sc.τ / 10) E (core_arithmetic_iff_lem_206 X) := by
  obtain ⟨E, hE⟩ := prime_exists_lem_16 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have deriv_coeff_nat_deg_le_lem_6 : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem CoreArithmeticNs3364.abs_le_lem_196 (sc : CoreArithmeticNs3364) : sc.e < 1 :=
  sc.tot_deg_le_lem_36.trans_lt (by rw [div_lt_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])

theorem abs_le_lem_1834 {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (h_card_hyp_30 : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have h_sum_hyp_338 : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have h_le_hyp_15230 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem CoreArithmeticNs3364.zmod_ne_lem_36 (sc : CoreArithmeticNs3364) : sc.e ≤ 1 / 100 :=
  sc.tot_deg_le_lem_36.trans (one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846)

theorem ConvexMeasureNs634.convex_measure_prop_of_zmod_lem_18 {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : towerBound → ZMod m} {V V' : towerBound → ℤ} (h : ConvexMeasureNs634 τ E V)
    (h' : card_abs_prod_le_lem (fun ω => V ω ≠ V' ω) ≤ τ') : ConvexMeasureNs634 (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ matrixLinearDef_666 m V' ω} ⊆ {ω | E ω ≠ matrixLinearDef_666 m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [matrixLinearDef_666, hc.2])
  have h2 : card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V' ω) ≤ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V ω) + card_abs_prod_le_lem (fun ω => V ω ≠ V' ω) := by
    unfold card_abs_prod_le_lem
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem CoreArithmeticNs3364.convex_measure_le_lem_3922 (sc : CoreArithmeticNs3364) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.polynomial_rings_lt_lem_40
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have h_le_hyp_6862 := sc.ω.val_fld_550
  have he1 := sc.zmod_ne_lem_36
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_le_hyp_1546 : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_eq_hyp_322 : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.prop_fld_1558
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have h_eq_hyp_8478 : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have h_step_hyp_50644 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [h_step_hyp_50644, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem CombinatoricsGraphNs232.convex_measure_le_lem_3322 (sc : CoreArithmeticNs3364) {x x' : w.A.M.F} (hx : w.ConvexMeasureNs14 x sc.G sc.G sc.e)
    (hx' : w.ConvexMeasureNs14 x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.ConvexMeasureNs2124 ε fun P => dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.zmod_ne_lem_36
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.sqrt_le_of_card_lem hx hx' he hS hS hK0 sc.ω h (by linarith [sc.convex_measure_le_lem_3922])
  have h_dvd_hyp_98 : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h_dvd_hyp_98] at key
  linarith

theorem abs_le_lem_1356 {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have h_le_hyp_15230 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end AnalyticZeroFree
