module

public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegralEq280
public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegrableSumEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLe1402

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology NumberField


theorem convex_measure_prop_lem_656 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (integralDef_38 a α) (Set.Ici 0) :=
  ⟨2, (convex_measure_prop_lem_828 ha ha' hα hα').lipschitzOnWith⟩

theorem log_prime_sum_eq_lem {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralDef_38 a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [integral_eq_lem_98 ha ha' hs, integral_eq_lem_280 ha ha' hs,
    log_prime_prop_of_sum_integral_lem ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem log_prime_abs_le_lem_2 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |artinGaloisDef_626 a α (Real.log x') - artinGaloisDef_626 a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [log_prime_sum_eq_lem_4 ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem sum_mem_lem_1386 {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    artinGaloisDef_626 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, artinGaloisDef_626 (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (integralDef_38 (a i) (α i)) := fun i =>
    convex_measure_prop_lem_828 (ha i) (ha' i) (hα i) (hα' i)
  unfold artinGaloisDef_626
  rw [show integralDef_38 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, integralDef_38 (a i) (α i) v from
    funext fun v => sum_mem_lem_174 s a α v]
  exact sum_mem_lem_2016 s (fun k => by fin_cases k <;> norm_num) hL ht

theorem abs_le_of_supp_lem_2 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |artinGaloisDef_626 a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨artinGaloisDef_626 a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (integralDef_44 (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have coreArithmeticDef_2274 := log_prime_sum_eq_lem_4 ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp matrix_linear_exists_lem_1318)
  rw [Real.log_one, Real.log_exp] at coreArithmeticDef_2274
  have primeSpectrumIdealPrimeDef : ∑' p : Nat.Primes, a p * Real.log p * (integralDef_44 (1 / p) / 1 -
      integralDef_44 (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (integralDef_44 (1 / n) / 1 -
        integralDef_44 (rexp t / n) / rexp t)) else 0 := by
    rw [← prime_sum_mem_of_supp_lem hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (integralDef_44 (1 / n) / 1 -
      integralDef_44 (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (integralDef_44 (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (integralDef_44 (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [primeSpectrumIdealPrimeDef, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at coreArithmeticDef_2274
  have hS : artinGaloisDef_626 a 0 t - (artinGaloisDef_626 a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (integralDef_44 (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (integralDef_44 (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have polynomial_rings_le_lem_1006 : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := abs_le_lem_1402            hy0 polynomial_rings_le_lem_1006 matrix_linear_exists_lem_1318
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have polynomial_rings_lt_lem_106 : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|integralDef_44 (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) matrix_linear_exists_lem_1318) (Real.exp_pos _).le

end AnalyticZeroFree
