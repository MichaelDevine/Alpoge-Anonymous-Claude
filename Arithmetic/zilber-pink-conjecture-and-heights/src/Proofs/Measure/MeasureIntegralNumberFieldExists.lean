module

public import Proofs.Measure.MeasureIntegrableIntegral82
public import Proofs.Measure.MeasureIntegrableIntegral58
public import Proofs.Measure.MeasurePrimeFilterLe11

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology NumberField


theorem nnreal_exists_lem_4 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (integralDef_8 a α) (Set.Ici 0) :=
  ⟨2, (aux_lem_14991 ha ha' hα hα').lipschitzOnWith⟩

theorem integral_complex_lem_10 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralDef_8 a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [integral_complex_lem_9 ha ha' hs, integral_complex_lem_20 ha ha' hs,
    integral_complex_lem_3 ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem log_sum_le_lem_12 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |auxDef_5374 a α (Real.log x') - auxDef_5374 a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [log_sum_lem_8 ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem sum_mem_of_finset_lem_48 {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    auxDef_5374 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, auxDef_5374 (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (integralDef_8 (a i) (α i)) := fun i =>
    aux_lem_14991 (ha i) (ha' i) (hα i) (hα' i)
  unfold auxDef_5374
  rw [show integralDef_8 (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, integralDef_8 (a i) (α i) v from
    funext fun v => sum_mem_of_finset_lem_9 s a α v]
  exact sum_eq_of_nnreal_finset_lem_19 s (fun k => by fin_cases k <;> norm_num) hL ht

theorem aux_le_lem_2356 {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |auxDef_5374 a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨auxDef_5374 a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (integralDef_11 (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have aux_sym_9449 : 0 ≤ t := by linarith
  have aux_sym_8526 := log_sum_lem_8 ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp aux_sym_9449)
  rw [Real.log_one, Real.log_exp] at aux_sym_8526
  have aux_sym_1270 : ∑' p : Nat.Primes, a p * Real.log p * (integralDef_11 (1 / p) / 1 -
      integralDef_11 (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (integralDef_11 (1 / n) / 1 -
        integralDef_11 (rexp t / n) / rexp t)) else 0 := by
    rw [← prime_sum_eq_lem_3 hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (integralDef_11 (1 / n) / 1 -
      integralDef_11 (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (integralDef_11 (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (integralDef_11 (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [aux_sym_1270, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at aux_sym_8526
  have hS : auxDef_5374 a 0 t - (auxDef_5374 a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (integralDef_11 (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (integralDef_11 (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have aux_sym_5826 : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := aux_le_lem_6142            hy0 aux_sym_5826 aux_sym_9449
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have aux_sym_4153 : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|integralDef_11 (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) aux_sym_9449) (Real.exp_pos _).le

end aux_sym_9833
