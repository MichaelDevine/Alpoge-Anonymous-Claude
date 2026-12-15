module
public import Proofs.AbelianHeights.CorollariesPolyDeriv4

@[expose] public section

namespace Corollaries

open scoped Polynomial

variable {L : Type} [Field L]

private lemma core_arithmetic_ne_zero_lem_576 {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma core_arithmetic_eq_lem_886 (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (core_arithmetic_ne_zero_lem_576 r.denom_ne_zero)] at h
  exact h.symm

theorem poly_deriv_eq_lem_32 (P Q : L[X]) (hQ : Q ≠ 0) :
    polyDerivDef_4 (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := core_arithmetic_ne_zero_lem_576 hQ
  have hd' := core_arithmetic_ne_zero_lem_576 r.denom_ne_zero
  have hm := core_arithmetic_eq_lem_886 r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have artin_galois_eq_lem_4406 : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) artin_galois_eq_lem_4406
  simp only [map_mul, map_add] at e1 e2
  unfold polyDerivDef_4
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem poly_deriv_eq_lem_42 {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    polyDerivDef_4 r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact poly_deriv_eq_lem_32 P Q hQ

theorem poly_deriv_eq_lem_108 (P : L[X]) :
    polyDerivDef_4 (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [poly_deriv_eq_lem_42 (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem core_arithmetic_eq_zero_lem_216 (c : L) : polyDerivDef_4 (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, poly_deriv_eq_lem_108]
  simp

theorem core_arithmetic_eq_zero_lem_864 : polyDerivDef_4 (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, poly_deriv_eq_lem_108]
  simp

theorem core_arithmetic_eq_zero_lem_816 : polyDerivDef_4 (0 : RatFunc L) = 0 := by
  have h := poly_deriv_eq_lem_108 (0 : L[X])
  simpa using h

theorem core_arithmetic_eq_zero_lem_364 (c : L) :
    polyDerivDef_4 (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, poly_deriv_eq_lem_108]
  simp

private lemma core_arithmetic_eq_lem_12800 (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem core_arithmetic_eq_lem_13242 (r s : RatFunc L) :
    polyDerivDef_4 (r + s) = polyDerivDef_4 r + polyDerivDef_4 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := core_arithmetic_ne_zero_lem_576 h1
  have a2 := core_arithmetic_ne_zero_lem_576 h2
  have hr := core_arithmetic_eq_lem_886 r
  have hs := core_arithmetic_eq_lem_886 s
  rw [poly_deriv_eq_lem_42 h1 (core_arithmetic_eq_lem_12800 r), poly_deriv_eq_lem_42 h2 (core_arithmetic_eq_lem_12800 s),
    poly_deriv_eq_lem_42 (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (core_arithmetic_ne_zero_lem_576 (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem core_arithmetic_eq_lem_14010 (r s : RatFunc L) :
    polyDerivDef_4 (r * s) = polyDerivDef_4 r * s + r * polyDerivDef_4 s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := core_arithmetic_ne_zero_lem_576 h1
  have a2 := core_arithmetic_ne_zero_lem_576 h2
  have hr := core_arithmetic_eq_lem_886 r
  have hs := core_arithmetic_eq_lem_886 s
  have coreArithmeticDef_1504 := core_arithmetic_eq_lem_12800 r
  have sum_eq_lem_1098 := core_arithmetic_eq_lem_12800 s
  rw [poly_deriv_eq_lem_42 h1 coreArithmeticDef_1504, poly_deriv_eq_lem_42 h2 sum_eq_lem_1098,
    poly_deriv_eq_lem_42 (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (core_arithmetic_ne_zero_lem_576 (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear coreArithmeticDef_1504 sum_eq_lem_1098
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem core_arithmetic_eq_lem_16284 (c : L) (r : RatFunc L) :
    polyDerivDef_4 (RatFunc.C c * r) = RatFunc.C c * polyDerivDef_4 r := by
  rw [core_arithmetic_eq_lem_14010, core_arithmetic_eq_zero_lem_216, zero_mul, zero_add]

theorem core_arithmetic_eq_lem_20234 (r : RatFunc L) : polyDerivDef_4 (-r) = -polyDerivDef_4 r := by
  have h := core_arithmetic_eq_lem_13242 r (-r)
  rw [add_neg_cancel, core_arithmetic_eq_zero_lem_816] at h
  linear_combination -h

theorem core_arithmetic_eq_lem_9406 (r s : RatFunc L) :
    polyDerivDef_4 (r - s) = polyDerivDef_4 r - polyDerivDef_4 s := by
  rw [sub_eq_add_neg, core_arithmetic_eq_lem_13242, core_arithmetic_eq_lem_20234, ← sub_eq_add_neg]

theorem sum_mem_lem_32 {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    polyDerivDef_4 (∑ i ∈ s, f i) = ∑ i ∈ s, polyDerivDef_4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, core_arithmetic_eq_zero_lem_816]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, core_arithmetic_eq_lem_13242, ih]

theorem core_arithmetic_eq_lem_12900 (r : RatFunc L) (n : ℕ) :
    polyDerivDef_4 (r ^ n) = n * r ^ (n - 1) * polyDerivDef_4 r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), poly_deriv_eq_lem_108]
    simp
  | succ n ih =>
    rw [pow_succ, core_arithmetic_eq_lem_14010, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem poly_deriv_eq_lem_16 (I : RatFunc L) (P : L[X]) :
    polyDerivDef_4 (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * polyDerivDef_4 I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, core_arithmetic_eq_lem_13242, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      core_arithmetic_eq_lem_14010, core_arithmetic_eq_lem_12900, core_arithmetic_eq_zero_lem_364]
    simp only [map_mul, map_natCast]
    ring

theorem core_arithmetic_eq_lem_7224 (r s : RatFunc L) (hs : s ≠ 0) :
    polyDerivDef_4 (r / s) = (polyDerivDef_4 r * s - r * polyDerivDef_4 s) / s ^ 2 := by
  have h := core_arithmetic_eq_lem_14010 (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - polyDerivDef_4 s * hc

end Corollaries
