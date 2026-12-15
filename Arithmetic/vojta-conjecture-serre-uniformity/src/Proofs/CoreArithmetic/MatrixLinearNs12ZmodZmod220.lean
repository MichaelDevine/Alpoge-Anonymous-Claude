module
public import Proofs.CoreArithmetic.MatrixLinearNs12PolySumZmod

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Real UpperHalfPlane

private noncomputable def zmodZmodDef_220 (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) : ℂ :=
  (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
    ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r)

private noncomputable def sumDef_152 (p k : ℕ) (b : ZMod p) (τ : ℍ) (d : ℕ) : ℂ :=
  ∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0

private noncomputable def mvpolyPolyDef_94 (p k : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (τ : ℍ) (x : ℕ × ℕ) : ℂ :=
  if x.1 = 0 then 0 else ((2 * π * Complex.I) ^ k)⁻¹ *
    ((if (x.1 : ZMod p) = a 0 then zmodZmodDef_220 p k (a 1) τ x.1 x.2 else 0) +
      (-1) ^ k * if (x.1 : ZMod p) = -a 0 then zmodZmodDef_220 p k (-a 1) τ x.1 x.2 else 0)

private lemma core_arithmetic_eq_lem_12198 (k : ℕ) :
    (-2 * π * Complex.I : ℂ) ^ k = (-1) ^ k * (2 * π * Complex.I) ^ k := by
  rw [show (-2 * π * Complex.I : ℂ) = -(2 * π * Complex.I) by ring, neg_pow]

private lemma norm_zmod_ne_zero_lem (k : ℕ) : (2 * π * Complex.I : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

private lemma norm_eq_of_zmod_lem_4 (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) :
    ‖zmodZmodDef_220 p k b τ d r‖ = ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ (d * r)) := by
  simp only [zmodZmodDef_220, norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, Complex.norm_natCast]
  ring

private lemma norm_le_of_zmod_lem_4 (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (b : ZMod p) (τ : ℍ) {d : ℕ}
    (hd : d ≠ 0) (r : ℕ) :
    ‖zmodZmodDef_220 p k b τ d r‖ ≤ ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      (‖Function.Periodic.qParam p τ‖ ^ (d - 1) *
        ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ r)) := by
  rw [norm_eq_of_zmod_lem_4]
  gcongr ?_ * ?_
  set t := ‖Function.Periodic.qParam p τ‖
  have matrix_linear_exists_lem_1318 : 0 ≤ t := norm_nonneg _
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := (UpperHalfPlane.norm_qParam_lt_one p τ).le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have h : d - 1 + r ≤ d * r := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc (r : ℝ) ^ (k - 1) * t ^ (d * r) ≤ (r : ℝ) ^ (k - 1) * t ^ (d - 1 + r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 h) (by positivity)
      _ = t ^ (d - 1) * ((r : ℝ) ^ (k - 1) * t ^ r) := by rw [pow_add]; ring

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_992 (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ) :
    Summable (mvpolyPolyDef_94 p k a τ) := by
  set t := ‖Function.Periodic.qParam p τ‖
  set K := ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖
  have ht : t < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have matrix_linear_exists_lem_1318 : 0 ≤ t := norm_nonneg _
  have hg : Summable fun d : ℕ => t ^ (d - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one matrix_linear_exists_lem_1318 ht
  have hf : Summable fun r : ℕ => (r : ℝ) ^ (k - 1) * t ^ r :=
    summable_pow_mul_geometric_of_norm_lt_one (k - 1) (by rwa [Real.norm_of_nonneg matrix_linear_exists_lem_1318])
  have hgf := (hg.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)).mul_left
    (‖((2 * π * Complex.I) ^ k)⁻¹‖ * (K + K))
  refine hgf.of_norm_bounded fun x => ?_
  obtain ⟨d, r⟩ := x
  by_cases hd : d = 0
  · simp only [mvpolyPolyDef_94, hd, ↓reduceIte, norm_zero]; positivity
  · simp only [mvpolyPolyDef_94, hd, ↓reduceIte]
    rw [norm_mul, mul_assoc _ (K + K)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    gcongr
    · split_ifs
      · exact norm_le_of_zmod_lem_4 p k hk _ τ hd r
      · simp only [norm_zero]; positivity
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      split_ifs
      · exact norm_le_of_zmod_lem_4 p k hk _ τ hd r
      · simp only [norm_zero]; positivity

private lemma has_sum_sum_mem_lem_4 {F : ℕ × ℕ → ℂ} {T : ℂ} (hF : HasSum F T)
    (h0 : ∀ x : ℕ × ℕ, x.1 * x.2 = 0 → F x = 0) :
    HasSum (fun m : ℕ => ∑ x ∈ m.divisorsAntidiagonal, F x) T := by
  let e : (Σ m : ℕ, m.divisorsAntidiagonal) → ℕ × ℕ := fun y => y.2.1
  have he : Function.Injective e := by
    rintro ⟨m, x, hx⟩ ⟨n, y, hy⟩ h
    simp only [e] at h
    subst h
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    obtain rfl : m = n := hx.1.symm.trans hy.1
    rfl
  have h_eq_hyp_8116 : HasSum (F ∘ e) T := (he.hasSum_iff fun x hx => h0 x (by
    by_contra coeff_ne_zero_of_val_lem
    exact hx ⟨⟨x.1 * x.2, x, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, coeff_ne_zero_of_val_lem⟩⟩, rfl⟩)).2 hF
  exact h_eq_hyp_8116.sigma fun m => Finset.hasSum _ F

private lemma core_arithmetic_eq_zero_of_zmod_lem (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ)
    (x : ℕ × ℕ) (hx : x.1 * x.2 = 0) : mvpolyPolyDef_94 p k a τ x = 0 := by
  rcases mul_eq_zero.1 hx with h | h
  · simp [mvpolyPolyDef_94, h]
  · have h0 : ∀ b d, zmodZmodDef_220 p k b τ d x.2 = 0 := fun b d => by
      simp [zmodZmodDef_220, h, zero_pow (by omega : k - 1 ≠ 0)]
    simp [mvpolyPolyDef_94, h0]

private lemma has_sum_zmod_eq_of_prime_lem (hL : CoreArithmeticNs752) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) {d : ℕ} (hd : d ≠ 0) :
    HasSum (fun r => mvpolyPolyDef_94 p k a τ (d, r)) (((2 * π * Complex.I) ^ k)⁻¹ *
      ((if (d : ZMod p) = a 0 then sumDef_152 p k (a 1) τ d else 0) +
        (-1) ^ k * if (d : ZMod p) = -a 0 then sumDef_152 p k (-a 1) τ d else 0)) := by
  simp only [mvpolyPolyDef_94, hd, ↓reduceIte]
  refine (HasSum.add ?_ (HasSum.mul_left _ ?_)).mul_left _
  · split_ifs
    · exact hL p k d (a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero
  · split_ifs
    · exact hL p k d (-a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero

private lemma sum_mem_of_prime_zmod_lem_2 (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) {m : ℕ}
    (hm : m ≠ 0) : ∑ x ∈ m.divisorsAntidiagonal, mvpolyPolyDef_94 p k a τ x =
      polySumZmodDef p k a m * Function.Periodic.qParam p τ ^ m := by
  have hs := Nat.sum_divisorsAntidiagonal (n := m) (fun d r => mvpolyPolyDef_94 p k a τ (d, r))
  simp only [Prod.mk.eta] at hs
  rw [hs, polySumZmodDef]
  simp only [hm, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have core_arithmetic_exists_lem_828 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h2 := norm_zmod_ne_zero_lem k
  simp only [mvpolyPolyDef_94, core_arithmetic_exists_lem_828, ↓reduceIte, zmodZmodDef_220, hdm]
  rw [core_arithmetic_eq_lem_12198, neg_mul (a 1)]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> simp only [h] <;> split_ifs <;> field_simp <;> ring

private noncomputable def core_arithmetic_eq_lem_11920 (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j : ℤ) : ℂ :=
  if (j : ZMod p) = a 0 then
    ∑' n : ℤ, (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0

private lemma zmod_eq_lem_504 (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j n : ℤ) :
    (if (fun i => ((![j, n] i : ℤ) : ZMod p)) = a then
        EisensteinSeries.eisSummand k ![j, n] τ else 0) =
      if (j : ZMod p) = a 0 then
        (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 := by
  have hc : ((fun i => ((![j, n] i : ℤ) : ZMod p)) = a) ↔
      ((j : ZMod p) = a 0 ∧ (n : ZMod p) = a 1) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [hc, ite_and, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  simp

private lemma has_sum_sum_eq_of_prime_lem (p k : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (a : Fin 2 → ZMod p)
    (τ : ℍ) : HasSum (core_arithmetic_eq_lem_11920 p k a τ) (∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) := by
  set f : (Fin 2 → ℤ) → ℂ := fun v =>
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  have hf : Summable f := by
    refine (EisensteinSeries.summable_norm_eisSummand (k := k) (by exact_mod_cast hk) τ).of_norm_bounded
      fun v => ?_
    simp only [f]
    split_ifs <;> simp
  have he : HasSum (f ∘ (finTwoArrowEquiv ℤ).symm) (∑' v, f v) :=
    ((finTwoArrowEquiv ℤ).symm.hasSum_iff).2 hf.hasSum
  refine he.prod_fiberwise fun j => ?_
  have hs := ((finTwoArrowEquiv ℤ).symm.summable_iff.2 hf).prod_factor j
  have h_abs_hyp_36 : ∀ n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) = if (j : ZMod p) = a 0 then
      (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 :=
    fun n => zmod_eq_lem_504 p k a τ j n
  have artin_galois_le_lem_3434 : core_arithmetic_eq_lem_11920 p k a τ j = ∑' n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) := by
    simp only [h_abs_hyp_36, core_arithmetic_eq_lem_11920]
    split_ifs <;> simp
  rw [artin_galois_le_lem_3434]
  exact hs.hasSum

private lemma zmod_eq_lem_330 (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    core_arithmetic_eq_lem_11920 p k a τ d = if (d : ZMod p) = a 0 then sumDef_152 p k (a 1) τ d else 0 := by
  simp [core_arithmetic_eq_lem_11920, sumDef_152]

private lemma zmod_eq_lem_22 (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    core_arithmetic_eq_lem_11920 p k a τ (-d) =
      (-1) ^ k * if (d : ZMod p) = -a 0 then sumDef_152 p k (-a 1) τ d else 0 := by
  have hsum : ∑' n : ℤ, (if (n : ZMod p) = a 1 then ((((-d : ℤ) : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      (-1) ^ k * sumDef_152 p k (-a 1) τ d := by
    rw [sumDef_152, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      if (n : ZMod p) = -a 1 then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_natCast, neg_inj]
    split_ifs
    · rw [show -(d : ℂ) * τ + n = -((d : ℂ) * τ + -n) by ring, neg_pow, mul_inv, ← inv_pow,
        inv_neg_one]
    · rw [mul_zero]
  rw [core_arithmetic_eq_lem_11920, hsum]
  simp only [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg]
  split_ifs <;> simp

private lemma core_arithmetic_eq_of_prime_zmod_lem_12 (hC : IsPolyPrimeSumLePred) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    polySumZmodDef p k a 0 = ((2 * π * Complex.I) ^ k)⁻¹ * core_arithmetic_eq_lem_11920 p k a τ 0 := by
  simp only [polySumZmodDef, core_arithmetic_eq_lem_11920, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
  by_cases h : a 0 = 0
  · simp only [h, ↓reduceIte, hC p k (a 1) hk]
    rw [inv_mul_cancel_left₀ (norm_zmod_ne_zero_lem k)]
  · simp [h, Ne.symm h]

theorem core_arithmetic_le_lem_5988 : IsCoreArithmeticEqPred840 := by
  intro hC hL p k _ a τ hk
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by omega
  set c : ℂ := ((2 * π * Complex.I) ^ k)⁻¹
  set S := ∑' v : Fin 2 → ℤ,
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  set R := core_arithmetic_eq_lem_11920 p k a τ
  have hRS : HasSum R S := has_sum_sum_eq_of_prime_lem p k hk a τ
  obtain ⟨T, hT⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_992 p k core_arithmetic_eq_lem_1694 a τ
  have artin_galois_le_lem_3434 : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d))) T := by
    refine hT.prod_fiberwise fun d => ?_
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte]
      simp [mvpolyPolyDef_94]
    · simp only [hd, ↓reduceIte, R, zmod_eq_lem_330, zmod_eq_lem_22]
      exact has_sum_zmod_eq_of_prime_lem hL p k core_arithmetic_eq_lem_1694 a τ hd
  have h_ne_hyp_320 : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d)))
      (c * (S + R 0) - 2 * c * R 0) := by
    convert (hRS.nat_add_neg.mul_left c).sub (hasSum_ite_eq (0 : ℕ) (2 * c * R 0)) using 1
    funext d
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte, Nat.cast_zero, neg_zero]
      ring
    · simp [hd]
  have h_val_lt_hyp_40 := artin_galois_le_lem_3434.unique h_ne_hyp_320
  have hm := has_sum_sum_mem_lem_4 hT (core_arithmetic_eq_zero_of_zmod_lem p k core_arithmetic_eq_lem_1694 a τ)
  convert hm.add (hasSum_ite_eq (0 : ℕ) (c * R 0)) using 1
  · funext m
    by_cases hm0 : m = 0
    · simp [hm0, core_arithmetic_eq_of_prime_zmod_lem_12 hC p k core_arithmetic_eq_lem_1694 a τ, R, c]
    · simp [hm0, sum_mem_of_prime_zmod_lem_2 p k a τ hm0]
  · rw [h_val_lt_hyp_40]
    ring

end Arithmetic2.Variants.MatrixLinearNs12
