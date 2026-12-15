import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section

namespace ExplicitBounds.Curves

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixDef_160 : Derivation K B B)

private theorem core_arithmetic_eq_lem_17572 (a b : B) : matrixDef_160 (a * b) = a * matrixDef_160 b + b * matrixDef_160 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem core_arithmetic_eq_lem_8272 (g u : B) (j : ℕ) :
    absDef_174 matrixDef_160 g u (j + 2) = g * matrixDef_160 (absDef_174 matrixDef_160 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (matrixDef_160 g * absDef_174 matrixDef_160 g u (j + 1)) := rfl

private theorem abs_eq_lem_312 {c : B} (hc : matrixDef_160 c = 0) (g u : B) :
    ∀ j, absDef_174 matrixDef_160 g (c * u) j = c * absDef_174 matrixDef_160 g u j
  | 0 => rfl
  | 1 => by simp [absDef_174, hc]
  | j + 2 => by
    rw [core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272, abs_eq_lem_312 hc g u (j + 1),
      core_arithmetic_eq_lem_17572, hc]
    ring

private theorem core_arithmetic_eq_of_abs_lem_48 (g u v : B) :
    ∀ j, absDef_174 matrixDef_160 g (u + v) j = absDef_174 matrixDef_160 g u j + absDef_174 matrixDef_160 g v j
  | 0 => rfl
  | 1 => map_add matrixDef_160 u v
  | j + 2 => by
    rw [core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272,
      core_arithmetic_eq_of_abs_lem_48 g u v (j + 1), map_add]
    ring

theorem core_arithmetic_eq_lem_13256 (p : ℕ) (g polynomial_rings_lt_lem_158 : B) {c : B} (hc : matrixDef_160 c = 0) (u : B) :
    ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 (c * u) = c * ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 u := by
  simp only [ideal_eq_lem_276, abs_eq_lem_312 matrixDef_160 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem core_arithmetic_eq_lem_13268 (p : ℕ) (g polynomial_rings_lt_lem_158 u v : B) :
    ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 (u + v) = ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 u + ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 v := by
  simp only [ideal_eq_lem_276, core_arithmetic_eq_of_abs_lem_48, mul_add, Finset.sum_add_distrib]
  ring

theorem ideal_mem_lem_252 (p : ℕ) (g polynomial_rings_lt_lem_158 u : B) :
    ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 u - g ^ (2 * p) * u ∈ Ideal.span {polynomial_rings_lt_lem_158} := by
  rw [ideal_eq_lem_276, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem ideal_mem_lem_124 {polynomial_rings_lt_lem_158 x : B} (n : ℕ) (hx : x ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ n}) :
    matrixDef_160 x ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [core_arithmetic_eq_lem_17572, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * matrixDef_160 polynomial_rings_lt_lem_158, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (Nat.sub_le n 1))

private theorem core_arithmetic_eq_lem_19802 (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    absDef_174 matrixDef_160 g (polynomial_rings_lt_lem_158 * E) 1 = polynomial_rings_lt_lem_158 * absDef_174 matrixDef_160 g E 1 + g * E := by
  simp only [absDef_174, core_arithmetic_eq_lem_17572, hw0]
  ring

private theorem abs_eq_lem_350 (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    ∀ j, absDef_174 matrixDef_160 g (polynomial_rings_lt_lem_158 * E) (j + 2) =
      polynomial_rings_lt_lem_158 * absDef_174 matrixDef_160 g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * absDef_174 matrixDef_160 g E (j + 1)
  | 0 => by
    rw [core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_19802 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0]
    simp only [absDef_174, map_add, core_arithmetic_eq_lem_17572, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := core_arithmetic_eq_lem_8272 matrixDef_160 g E j
    rw [core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272 matrixDef_160 g E (j + 1),
      abs_eq_lem_350 g polynomial_rings_lt_lem_158 E hw0 j]
    simp only [map_add, core_arithmetic_eq_lem_17572, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem ideal_abs_mem_lem_6 (p : ℕ) (g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E : B)
    (hw1 : matrixDef_160 abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * g)) :
    ∀ j, absDef_174 matrixDef_160 g (abelianHeightsDef_260 * E) j - abelianHeightsDef_260 * absDef_174 matrixDef_160 g E j ∈
      Ideal.span {polynomial_rings_lt_lem_158 ^ (p - j)}
  | 0 => by simp [absDef_174]
  | 1 => by
    rw [absDef_174, absDef_174, core_arithmetic_eq_lem_17572, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := ideal_abs_mem_lem_6 p g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E hw1 (j + 1)
    have hD := ideal_mem_lem_124 matrixDef_160 _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {polynomial_rings_lt_lem_158 ^ (p - (j + 1))} ≤ Ideal.span {polynomial_rings_lt_lem_158 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (by omega))
    have hw : matrixDef_160 abelianHeightsDef_260 ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow polynomial_rings_lt_lem_158 (by omega))))
    have heq : absDef_174 matrixDef_160 g (abelianHeightsDef_260 * E) (j + 2) - abelianHeightsDef_260 * absDef_174 matrixDef_160 g E (j + 2) =
        g * matrixDef_160 (absDef_174 matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1) - abelianHeightsDef_260 * absDef_174 matrixDef_160 g E (j + 1)) +
          g * absDef_174 matrixDef_160 g E (j + 1) * matrixDef_160 abelianHeightsDef_260 - ((2 * j + 1 : ℕ) : B) * matrixDef_160 g *
          (absDef_174 matrixDef_160 g (abelianHeightsDef_260 * E) (j + 1) - abelianHeightsDef_260 * absDef_174 matrixDef_160 g E (j + 1)) := by
      rw [core_arithmetic_eq_lem_8272, core_arithmetic_eq_lem_8272, map_sub, core_arithmetic_eq_lem_17572 matrixDef_160 abelianHeightsDef_260]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem core_arithmetic_eq_of_abs_sum_lem_2 (p : ℕ) [CharP K p] (g polynomial_rings_lt_lem_158 E : B) (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (polynomial_rings_lt_lem_158 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-polynomial_rings_lt_lem_158) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          absDef_174 matrixDef_160 g (polynomial_rings_lt_lem_158 * E) j =
      (-polynomial_rings_lt_lem_158) ^ (n + 1) * polynomial_rings_lt_lem_158 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * absDef_174 matrixDef_160 g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      core_arithmetic_eq_lem_19802 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      core_arithmetic_eq_of_abs_sum_lem_2 p g polynomial_rings_lt_lem_158 E hw0 n (by omega), abs_eq_lem_350 matrixDef_160 g polynomial_rings_lt_lem_158 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem ideal_mem_of_prime_lem_4 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g polynomial_rings_lt_lem_158 E : B)
    (hw0 : matrixDef_160 polynomial_rings_lt_lem_158 = g) :
    ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 (polynomial_rings_lt_lem_158 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [ideal_eq_lem_276, core_arithmetic_eq_of_abs_sum_lem_2 matrixDef_160 (q + 2) g polynomial_rings_lt_lem_158 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * absDef_174 matrixDef_160 g E (q + 1), by ring⟩

theorem ideal_mem_lem_148 (p : ℕ) (g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E : B) (hw1 : matrixDef_160 abelianHeightsDef_260 = -(polynomial_rings_lt_lem_158 ^ (p - 1) * g)) :
    ideal_eq_lem_276 p matrixDef_160 g polynomial_rings_lt_lem_158 (abelianHeightsDef_260 * E) ∈ Ideal.span {polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} := by
  have h1 : abelianHeightsDef_260 ∈ Ideal.span ({polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} : Set B) := Ideal.subset_span (by simp)
  have h0 : polynomial_rings_lt_lem_158 ^ p ∈ Ideal.span ({polynomial_rings_lt_lem_158 ^ p, abelianHeightsDef_260} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (ideal_abs_mem_lem_6 matrixDef_160 p g polynomial_rings_lt_lem_158 abelianHeightsDef_260 E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have deriv_coeff_nat_deg_le_lem_6 : polynomial_rings_lt_lem_158 ^ p = polynomial_rings_lt_lem_158 ^ j * polynomial_rings_lt_lem_158 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [deriv_coeff_nat_deg_le_lem_6, neg_pow]
  ring

end ExplicitBounds.Curves
