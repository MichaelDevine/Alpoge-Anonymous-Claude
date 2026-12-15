import Proofs.WittSubspace.DCoreArithmeticNs626

noncomputable section

namespace Arithmetic2.D

namespace CoreArithmeticNs2592

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixDef_160 : Derivation K B B)

theorem core_arithmetic_eq_lem_17572 (a b : B) : matrixDef_160 (a * b) = a * matrixDef_160 b + b * matrixDef_160 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem core_arithmetic_eq_lem_24064 (g u : B) : idealSumDef matrixDef_160 g u 1 = matrixDef_160 u := rfl

theorem core_arithmetic_eq_lem_13478 (g u : B) (j : ℕ) :
    idealSumDef matrixDef_160 g u (j + 2) =
      g * matrixDef_160 (idealSumDef matrixDef_160 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixDef_160 g * idealSumDef matrixDef_160 g u (j + 1)) := rfl

theorem core_arithmetic_eq_lem_14620 (g u : B) (j : ℕ) :
    idealSumDef matrixDef_160 g u (j + 1 + 1) =
      g * matrixDef_160 (idealSumDef matrixDef_160 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixDef_160 g * idealSumDef matrixDef_160 g u (j + 1)) := rfl

theorem core_arithmetic_eq_lem_2000 {c : B} (hc : matrixDef_160 c = 0) (g u : B) (j : ℕ) :
    idealSumDef matrixDef_160 g (c * u) j = c * idealSumDef matrixDef_160 g u j := by
  have key : ∀ j, idealSumDef matrixDef_160 g (c * u) j = c * idealSumDef matrixDef_160 g u j ∧
      idealSumDef matrixDef_160 g (c * u) (j + 1) = c * idealSumDef matrixDef_160 g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_17572, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [core_arithmetic_eq_lem_14620, core_arithmetic_eq_lem_14620, ih.2, core_arithmetic_eq_lem_17572, hc]
      ring
  exact (key j).1

theorem core_arithmetic_eq_lem_10694 (g u v : B) (j : ℕ) : idealSumDef matrixDef_160 g (u + v) j = idealSumDef matrixDef_160 g u j + idealSumDef matrixDef_160 g v j := by
  have key : ∀ j, idealSumDef matrixDef_160 g (u + v) j = idealSumDef matrixDef_160 g u j + idealSumDef matrixDef_160 g v j ∧
      idealSumDef matrixDef_160 g (u + v) (j + 1) = idealSumDef matrixDef_160 g u (j + 1) + idealSumDef matrixDef_160 g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_24064, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [core_arithmetic_eq_lem_14620 matrixDef_160 g (u + v), core_arithmetic_eq_lem_14620 matrixDef_160 g u, core_arithmetic_eq_lem_14620 matrixDef_160 g v, ih.2, map_add]
      ring
  exact (key j).1

theorem core_arithmetic_eq_lem_3802 (p : ℕ) (g polynomial_rings_lt_lem_158 : B) {c : B} (hc : matrixDef_160 c = 0) (u : B) :
    proj p matrixDef_160 g polynomial_rings_lt_lem_158 (c * u) = c * proj p matrixDef_160 g polynomial_rings_lt_lem_158 u := by
  simp only [proj, core_arithmetic_eq_lem_2000 matrixDef_160 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem core_arithmetic_eq_lem_4094 (p : ℕ) (g polynomial_rings_lt_lem_158 u v : B) :
    proj p matrixDef_160 g polynomial_rings_lt_lem_158 (u + v) = proj p matrixDef_160 g polynomial_rings_lt_lem_158 u + proj p matrixDef_160 g polynomial_rings_lt_lem_158 v := by
  simp only [proj, core_arithmetic_eq_lem_10694, mul_add, Finset.sum_add_distrib]
  ring

theorem ideal_mem_lem_180 (p : ℕ) (g polynomial_rings_lt_lem_158 u : B) :
    proj p matrixDef_160 g polynomial_rings_lt_lem_158 u - g ^ (2 * p) * u ∈ Ideal.span {polynomial_rings_lt_lem_158} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem ideal_mem_lem_124 {polynomial_rings_lt_lem_158 x : B} (n : ℕ) (hx : x ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ n}) :
    matrixDef_160 x ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [core_arithmetic_eq_lem_17572, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * matrixDef_160 polynomial_rings_lt_lem_158, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (Nat.sub_le n 1))

theorem core_arithmetic_eq_lem_12448 (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    idealSumDef matrixDef_160 g (polynomial_rings_lt_lem_158 * E) 1 = polynomial_rings_lt_lem_158 * idealSumDef matrixDef_160 g E 1 + g * E := by
  rw [core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_17572, hw0]
  ring

theorem core_arithmetic_eq_lem_2076 (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) (i : ℕ) :
    idealSumDef matrixDef_160 g (polynomial_rings_lt_lem_158 * E) (i + 2) =
      polynomial_rings_lt_lem_158 * idealSumDef matrixDef_160 g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * idealSumDef matrixDef_160 g E (i + 1) := by
  induction i with
  | zero =>
    rw [core_arithmetic_eq_lem_13478 matrixDef_160 g (polynomial_rings_lt_lem_158 * E) 0, core_arithmetic_eq_lem_13478 matrixDef_160 g E 0]
    simp only [zero_add, core_arithmetic_eq_lem_12448 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0, core_arithmetic_eq_lem_24064, map_add, core_arithmetic_eq_lem_17572, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := core_arithmetic_eq_lem_13478 matrixDef_160 g E i
    rw [core_arithmetic_eq_lem_13478 matrixDef_160 g (polynomial_rings_lt_lem_158 * E) (i + 1), core_arithmetic_eq_lem_13478 matrixDef_160 g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, core_arithmetic_eq_lem_17572, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem ideal_mem_lem_70 (p : ℕ) (g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E : B) (hw1 : matrixDef_160 abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * g)) (j : ℕ) :
    idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) j - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E j ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (p - j)} := by
  have key : ∀ j, (idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) j - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E j ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (p - j)}) ∧
      (idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1) - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E (j + 1) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show abelianHeightsDef_260 * E - abelianHeightsDef_260 * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_24064, core_arithmetic_eq_lem_17572, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := ideal_mem_lem_124 matrixDef_160 _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1 + 1) - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E (j + 1 + 1) =
          g * matrixDef_160 (idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1) - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E (j + 1)) +
            g * (idealSumDef matrixDef_160 g E (j + 1) * matrixDef_160 abelianHeightsDef_260) -
            ((2 * j + 1 : ℕ) : B) * matrixDef_160 g * (idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1) - abelianHeightsDef_260 * idealSumDef matrixDef_160 g E (j + 1)) := by
        rw [core_arithmetic_eq_lem_14620 matrixDef_160 g (abelianHeightsDef_260 * E) j, core_arithmetic_eq_lem_14620 matrixDef_160 g E j, map_sub, core_arithmetic_eq_lem_17572 matrixDef_160 abelianHeightsDef_260]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (by omega))))
  exact (key j).1

theorem sum_mem_lem_2110 (p : ℕ) [CharP K p] (g polynomial_rings_lt_lem_158 v E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g)
    (core_arithmetic_eq_lem_15176 : v = -polynomial_rings_lt_lem_158) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (polynomial_rings_lt_lem_158 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * idealSumDef matrixDef_160 g (polynomial_rings_lt_lem_158 * E) j =
      v ^ (n + 1) * polynomial_rings_lt_lem_158 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        idealSumDef matrixDef_160 g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, core_arithmetic_eq_lem_12448 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (polynomial_rings_lt_lem_158 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * core_arithmetic_eq_lem_15176
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, core_arithmetic_eq_lem_2076 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * idealSumDef matrixDef_160 g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * idealSumDef matrixDef_160 g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * idealSumDef matrixDef_160 g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * core_arithmetic_eq_lem_15176

theorem ideal_mem_of_prime_lem_10 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    proj p matrixDef_160 g polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p} := by
  have h2 := hp.out.two_le
  have key := sum_mem_lem_2110 matrixDef_160 p g polynomial_rings_lt_lem_158 (-polynomial_rings_lt_lem_158) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * idealSumDef matrixDef_160 g E (p - 2 + 1), ?_⟩
  have hw : polynomial_rings_lt_lem_158 ^ p = polynomial_rings_lt_lem_158 ^ (p - 2 + 1) * polynomial_rings_lt_lem_158 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem ideal_mem_lem_96 (p : ℕ) (g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E : B) (hw1 : matrixDef_160 abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * g)) :
    proj p matrixDef_160 g polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} := by
  have h1 : abelianHeightsDef_260 ∈ Ideal.span ({polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} : Set B) := Ideal.subset_span (by simp)
  have h0 : polynomial_rings_lt_lem_158 ^ p ∈ Ideal.span ({polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm abelianHeightsDef_260 E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have h_le_hyp_1098 : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (ideal_mem_lem_70 matrixDef_160 p g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E hw1 j)
    have hX : idealSumDef matrixDef_160 g (abelianHeightsDef_260 * E) j = idealSumDef matrixDef_160 g E j * abelianHeightsDef_260 + z * polynomial_rings_lt_lem_158 ^ (p - j) := by
      rw [hz]
      ring
    have deriv_coeff_nat_deg_le_lem_6 : polynomial_rings_lt_lem_158 ^ p = polynomial_rings_lt_lem_158 ^ j * polynomial_rings_lt_lem_158 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' h_le_hyp_1098]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * polynomial_rings_lt_lem_158 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (idealSumDef matrixDef_160 g E j * abelianHeightsDef_260 + z * polynomial_rings_lt_lem_158 ^ (p - j)) =
        ((-1) ^ j * polynomial_rings_lt_lem_158 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * idealSumDef matrixDef_160 g E j) * abelianHeightsDef_260 +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * polynomial_rings_lt_lem_158 ^ p := by
      rw [deriv_coeff_nat_deg_le_lem_6]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end CoreArithmeticNs2592

theorem ideal_eq_lem_276 : CoreArithmeticNs2592 := by
  unfold CoreArithmeticNs2592
  intro p _ K _ _ B _ _ _ matrixDef_160 g polynomial_rings_lt_lem_158 abelianHeightsDef_260 _ hw0 hw1
  refine ⟨fun c u hc => CoreArithmeticNs2592.core_arithmetic_eq_lem_3802 matrixDef_160 p g polynomial_rings_lt_lem_158 hc u, fun u v => CoreArithmeticNs2592.core_arithmetic_eq_lem_4094 matrixDef_160 p g polynomial_rings_lt_lem_158 u v,
    fun u => CoreArithmeticNs2592.ideal_mem_lem_180 matrixDef_160 p g polynomial_rings_lt_lem_158 u, fun E => ⟨?_, CoreArithmeticNs2592.ideal_mem_lem_96 matrixDef_160 p g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (CoreArithmeticNs2592.ideal_mem_of_prime_lem_10 matrixDef_160 p g polynomial_rings_lt_lem_158 E hw0)

end Arithmetic2.D
