import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs474

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_10274 {x : Γ} (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (-IsPolynomialRingsIffPred48 x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem polynomial_rings_ne_zero_lem_152 (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_eq_lem_122 (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem artin_galois_ne_zero_lem_100 (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem artin_galois_ne_zero_lem_282 (a : ℝ) (b : ℤ) : IsPolynomialRingsIffPred48 (mk a b) = -b := by simp [mk, IsPolynomialRingsIffPred48]
theorem artin_galois_eq_lem_9110 (a : ℝ) (b : ℤ) : matrixLinearDef_900 (mk a b) = a := by simp [mk, matrixLinearDef_900]

theorem artin_galois_iff_lem_486 (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem artin_galois_ne_zero_lem_10 : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem norm_eventually_lem_12 : IsPolynomialRingsIffPred48 1 = 0 := by rw [artin_galois_ne_zero_lem_10, artin_galois_ne_zero_lem_282]; rfl
theorem matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 1 = 0 := by rw [artin_galois_ne_zero_lem_10, artin_galois_eq_lem_9110]

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy, artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]; ring

theorem polynomial_rings_eq_lem_1778 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  rw [artin_galois_eq_lem_10274 hx, artin_galois_ne_zero_lem_100, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]

theorem combinatorics_graph_eq_lem_4784 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x / y) = IsPolynomialRingsIffPred48 x - IsPolynomialRingsIffPred48 y := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_252 hx (inv_ne_zero hy), polynomial_rings_eq_lem_1778 hy]; ring

theorem abs_ne_zero_lem_230 {x : Γ} (hx : x ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem sum_prod_mem_lem_214 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    IsPolynomialRingsIffPred48 (∏ i ∈ s, f i) = ∑ i ∈ s, IsPolynomialRingsIffPred48 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [norm_eventually_lem_12]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, artin_galois_ne_zero_lem_252 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem val_iff_lem {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x) := by
  conv_lhs => rw [artin_galois_eq_lem_10274 hx, artin_galois_eq_lem_10274 hy]
  rw [artin_galois_iff_lem_486]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem combinatorics_graph_iff_lem_6 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ matrixLinearDef_900 x < matrixLinearDef_900 y ∨ (matrixLinearDef_900 x = matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 y < IsPolynomialRingsIffPred48 x) := by
  rw [← not_le, val_iff_lem hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (matrixLinearDef_900 x) (matrixLinearDef_900 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h_eq_hyp_8490, h2'⟩) <;> linarith

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)

theorem combinatorics_graph_iff_lem_468 {g : F} (hg : g ≠ 0) : S.polynomial_rings_lt_lem_158 g = mk (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) 0 := by
  conv_lhs => rw [artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.prop_fld_810]; rfl

theorem combinatorics_graph_iff_lem_34 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y ↔ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 y) := by
  rw [combinatorics_graph_iff_lem_6 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.prop_fld_810, S.prop_fld_810]
  simp

theorem combinatorics_graph_iff_lem_164 {x : F} (hx : x ≠ 0) : S.polynomial_rings_lt_lem_158 x = 1 ↔ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) = 0 := by
  constructor
  · intro h; rw [h, matrix_linear_eq_zero_lem_146]
  · intro h; rw [combinatorics_graph_iff_lem_468 S hx, h, artin_galois_ne_zero_lem_10]

theorem combinatorics_graph_ne_zero_lem_514 {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [combinatorics_graph_iff_lem_34 S hx hy] at h
  rw [combinatorics_graph_iff_lem_6 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem combinatorics_graph_eq_lem_4924 {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d x) = IsPolynomialRingsIffPred48 (S.w d y) := by
  have := combinatorics_graph_ne_zero_lem_514 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem combinatorics_graph_iff_lem_492 {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
  have matrixLinearDef_936 : g ≠ 0 := by rintro rfl; simp at hg
  rw [val_iff_lem ((Valuation.ne_zero_iff _).mpr matrixLinearDef_936) one_ne_zero, norm_eventually_lem_12, matrix_linear_eq_zero_lem_146, S.size, hg, matrix_linear_eq_zero_lem_146]
  simp

theorem combinatorics_graph_iff_lem_144 {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < IsPolynomialRingsIffPred48 (S.w d g) := by
  have matrixLinearDef_936 : g ≠ 0 := by rintro rfl; simp at hg
  rw [combinatorics_graph_iff_lem_6 ((Valuation.ne_zero_iff _).mpr matrixLinearDef_936) one_ne_zero, norm_eventually_lem_12, matrix_linear_eq_zero_lem_146, S.size, hg, matrix_linear_eq_zero_lem_146]
  simp

theorem combinatorics_graph_le_lem_468 {c : K} (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (algebraMap K F c)) ≤ 0 := by
    rw [val_iff_lem ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, matrix_linear_eq_zero_lem_146] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [val_iff_lem ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, matrix_linear_eq_zero_lem_146, norm_eventually_lem_12, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem combinatorics_graph_eq_lem_3746 {c : K} (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, matrix_linear_eq_zero_lem_146, artin_galois_ne_zero_lem_10]; rfl

theorem combinatorics_graph_lt_lem_668 {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1) {d : S.Dir} (hd : IsPolynomialRingsIffPred48 (S.w d g) < 0) {c : K}
    (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, combinatorics_graph_iff_lem_492 S hg]; omega
  exact lt_of_le_of_lt (combinatorics_graph_le_lem_468 S hc d) h1

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

theorem norm_sum_le_lem_2 (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o h_step_hyp_41280 : ℤ) (sum_mem_lem_736 : Fin r → ℤ) (h_step_hyp_59630 : o < 0 → ∀ i, sum_mem_lem_736 i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ sum_mem_lem_736 i)
    (huniq : ∀ i j, 0 < sum_mem_lem_736 i → 0 < sum_mem_lem_736 j → i = j) (c1 : o - 1 ≤ h_step_hyp_41280) (c2 : 0 ≤ o → 0 ≤ h_step_hyp_41280)
    (matrix_linear_eq_lem_12938 : X → o ≤ h_step_hyp_41280) (h_le_hyp_182 : ∀ i, sum_mem_lem_736 i - 1 ≤ h_step_hyp_41280) (h_le_hyp_12328 : X → ∀ i, sum_mem_lem_736 i ≤ h_step_hyp_41280)
    (val_iff_lem_160 : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < sum_mem_lem_736 i → (k i : ℤ) ∣ sum_mem_lem_736 i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (sum_mem_lem_736 i) : ℤ) : ℚ) / k i ≤ ((h_step_hyp_41280 - ∑ i, sum_mem_lem_736 i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have h_step_hyp_40996 := h_step_hyp_59630 ho
    have IsConvexMeasureExistsPred82 : ∀ i, ((max 0 (sum_mem_lem_736 i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [h_step_hyp_40996 i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => IsConvexMeasureExistsPred82 i)]
    simp only [h_step_hyp_40996, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := matrix_linear_eq_lem_12938 hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ h_step_hyp_41280 := by exact_mod_cast matrix_linear_eq_lem_12938 hX
      nlinarith
    · have hd := (val_iff_lem_160 hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ h_step_hyp_41280 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < sum_mem_lem_736 i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → sum_mem_lem_736 j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, sum_mem_lem_736 j = sum_mem_lem_736 i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (sum_mem_lem_736 j) : ℤ) : ℚ) / k j = (sum_mem_lem_736 i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have h_le_hyp_10258 : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (sum_mem_lem_736 i : ℚ) ≤ h_step_hyp_41280 := by exact_mod_cast h_le_hyp_12328 hX i
        have : (0 : ℚ) ≤ (sum_mem_lem_736 i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) h_le_hyp_10258.le
        linarith
      · have hd := (val_iff_lem_160 hX).2 i hi
        have hle : (k i : ℤ) ≤ sum_mem_lem_736 i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (sum_mem_lem_736 i : ℚ) / k i := by
          rw [le_div_iff₀ h_le_hyp_10258, one_mul]; exact_mod_cast hle
        have : (sum_mem_lem_736 i : ℚ) - 1 ≤ h_step_hyp_41280 := by exact_mod_cast h_le_hyp_182 i
        linarith
    · push Not at hex
      have h0 : ∀ i, sum_mem_lem_736 i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

theorem sum_le_lem_116 {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (core_arithmetic_exists_lem_828 : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (IsConvexMeasureExistsPred82 : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (matrix_linear_exists_lem_288 : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have h_le_hyp_1950 : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) core_arithmetic_exists_lem_828)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, IsConvexMeasureExistsPred82]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => matrix_linear_exists_lem_288 d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos h_le_hyp_1950 this
  linarith

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)

def IsCombinatoricsGraphNeZeroPred (X : Set S.Dir) (t : F) : Prop := ArtinGaloisNs758 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t) →
    ∀ d, IsPolynomialRingsIffPred48 (S.w d g) - 1 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) ∧ (0 ≤ IsPolynomialRingsIffPred48 (S.w d g) → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (D g))) ∧
      (d ∈ X → IsPolynomialRingsIffPred48 (S.w d g) ≤ IsPolynomialRingsIffPred48 (S.w d (D g)))

theorem combinatorics_graph_eq_lem_4782 {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1) {d0 : S.Dir} (core_arithmetic_exists_lem_828 : IsPolynomialRingsIffPred48 (S.w d0 g) < 0) {c : K}
    (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1) : S.polynomial_rings_lt_lem_158 (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact combinatorics_graph_lt_lem_668 S hg core_arithmetic_exists_lem_828 hc
  have matrixLinearDef_936 : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, IsPolynomialRingsIffPred48] at core_arithmetic_exists_lem_828; simp at core_arithmetic_exists_lem_828
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact matrixLinearDef_936 e.symm
  rw [combinatorics_graph_iff_lem_164 S h0, ← S.size d0, e, S.size, hg, matrix_linear_eq_zero_lem_146]

theorem matrix_linear_prop_of_matrix_lem (X : Set S.Dir) {t : F} (hT : IsCombinatoricsGraphNeZeroPred S X t) {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1) {d0 : S.Dir}
    (core_arithmetic_exists_lem_828 : IsPolynomialRingsIffPred48 (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.polynomial_rings_lt_lem_158 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.polynomial_rings_lt_lem_158 (algebraMap K F (c i - c j)) = 1)
    (log_height_le_lem_26 : ∀ d, d ∉ X → (IsPolynomialRingsIffPred48 (S.w d g) < 0 → (l : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d g)) ∧ ∀ i,
      0 < IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i))))
    (h_exists_hyp_178 : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, h_step_hyp_51100⟩ := hT
  have matrixLinearDef_936 : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have h_step_hyp_20064 : ∀ i, S.polynomial_rings_lt_lem_158 (gi i) = 1 := fun i => combinatorics_graph_eq_lem_4782 S hg core_arithmetic_exists_lem_828 (hc i).1
  have h_ne_zero_hyp_1298 : ∀ i, gi i ≠ 0 := fun i h => by have := h_step_hyp_20064 i; rw [h] at this; simp at this
  have h_step_hyp_5054 : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have h_eq_hyp_8770 : S.polynomial_rings_lt_lem_158 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_ne_zero_hyp_678 : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at h_exists_hyp_178; exact h_eq_hyp_8770 h_exists_hyp_178.symm
  have cg := h_step_hyp_51100 g matrixLinearDef_936 h_exists_hyp_178
  have h_step_hyp_57084 : ∀ i d, IsPolynomialRingsIffPred48 (S.w d (gi i)) - 1 ≤ IsPolynomialRingsIffPred48 (S.w d (D g)) ∧
      (0 ≤ IsPolynomialRingsIffPred48 (S.w d (gi i)) → 0 ≤ IsPolynomialRingsIffPred48 (S.w d (D g))) ∧
      (d ∈ X → IsPolynomialRingsIffPred48 (S.w d (gi i)) ≤ IsPolynomialRingsIffPred48 (S.w d (D g))) := fun i d => by
    have := h_step_hyp_51100 (gi i) (h_ne_zero_hyp_1298 i) (by rw [h_step_hyp_5054 i, h_step_hyp_20064 i, ← hg]; exact h_exists_hyp_178) d
    rwa [h_step_hyp_5054 i] at this
  set h := D g / ∏ i, gi i with hh
  have absDef_564 : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_ne_zero_hyp_1298 i
  have h0 : h ≠ 0 := div_ne_zero h_ne_zero_hyp_678 absDef_564
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have h_le_hyp_10100 : ∀ d, IsPolynomialRingsIffPred48 (S.w d h) = IsPolynomialRingsIffPred48 (S.w d (D g)) - ∑ i, IsPolynomialRingsIffPred48 (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, combinatorics_graph_eq_lem_4784 (nz d h_ne_zero_hyp_678) (nz d absDef_564), map_prod, sum_prod_mem_lem_214 _ _ fun i => nz d (h_ne_zero_hyp_1298 i)]
  have pole : ∀ d, IsPolynomialRingsIffPred48 (S.w d g) < 0 → ∀ i, IsPolynomialRingsIffPred48 (S.w d (gi i)) = IsPolynomialRingsIffPred48 (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact combinatorics_graph_lt_lem_668 S hg hd (hc i).1
  have h_le_hyp_3684 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) → ∀ i, 0 ≤ IsPolynomialRingsIffPred48 (S.w d (gi i)) := by
    intro d hd i
    rw [← combinatorics_graph_iff_lem_492 S (h_step_hyp_20064 i)]
    have h1 := (combinatorics_graph_iff_lem_492 S hg d).mpr hd
    have h2 := combinatorics_graph_le_lem_468 S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < IsPolynomialRingsIffPred48 (S.w d (gi i)) → 0 < IsPolynomialRingsIffPred48 (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← combinatorics_graph_iff_lem_144 S (h_step_hyp_20064 i)] at hi
    rw [← combinatorics_graph_iff_lem_144 S (h_step_hyp_20064 j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := combinatorics_graph_eq_lem_3746 S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have h_step_hyp_66 : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, IsPolynomialRingsIffPred48 (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | IsPolynomialRingsIffPred48 (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (IsPolynomialRingsIffPred48 (S.w d (gi i))) = IsPolynomialRingsIffPred48 (S.w d (gi i)) + max 0 (-IsPolynomialRingsIffPred48 (S.w d g)) := by
    intro d i
    rcases lt_or_ge (IsPolynomialRingsIffPred48 (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := h_le_hyp_3684 d ho i; omega
  have h_mem_hyp_1756 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show IsPolynomialRingsIffPred48 (S.w d0 g) ≠ 0 by omega))
  refine sum_le_lem_116 s r k l (fun d => ((max 0 (-IsPolynomialRingsIffPred48 (S.w d g)) : ℤ) : ℚ)) (fun d => (IsPolynomialRingsIffPred48 (S.w d h) : ℚ))
    (fun i d => ((max 0 (IsPolynomialRingsIffPred48 (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 h_mem_hyp_1756 (by exact_mod_cast (show 0 < max 0 (-IsPolynomialRingsIffPred48 (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (IsPolynomialRingsIffPred48 (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := norm_sum_le_lem_2 r k l kpos h_step_hyp_66 (d ∈ X) (IsPolynomialRingsIffPred48 (S.w d g)) (IsPolynomialRingsIffPred48 (S.w d (D g)))
      (fun i => IsPolynomialRingsIffPred48 (S.w d (gi i))) (pole d) (h_le_hyp_3684 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (h_step_hyp_57084 i d).1) (fun hX i => (h_step_hyp_57084 i d).2.2 hX) (fun hX => log_height_le_lem_26 d hX)
    rw [← h_le_hyp_10100 d] at this
    exact this

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

theorem coprime_le_lem_10 {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem combinatorics_graph_le_lem_3200 {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem combinatorics_graph_lt_lem_122 {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (combinatorics_graph_le_lem_3200 h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)

theorem core_arithmetic_lt_lem_238 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by
  have := S.small; simpa using this

theorem combinatorics_graph_le_lem_1160 {x : F} (hx : S.polynomial_rings_lt_lem_158 x ≤ 1) : S.polynomial_rings_lt_lem_158 (2 * x) < 1 := by
  rw [map_mul]
  calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 2 * 1 := mul_le_mul_right hx _
    _ = S.polynomial_rings_lt_lem_158 2 := mul_one _
    _ < 1 := core_arithmetic_lt_lem_238 S

theorem core_arithmetic_le_of_inj_lem_6 {X : Set S.Dir} {t : F} (hT : IsCombinatoricsGraphNeZeroPred S X t) {g : F} (hg : S.polynomial_rings_lt_lem_158 g = 1)
    (hna : S.polynomial_rings_lt_lem_158 (D g * t) ≠ S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)) : ∃ a, S.polynomial_rings_lt_lem_158 (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, h_prod_le_hyp_10⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (core_arithmetic_lt_lem_238 S)
  set e := g - a ^ 2 - t * b ^ 2 with h_step_hyp_55846
  have hs1 : S.polynomial_rings_lt_lem_158 (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [h_step_hyp_55846]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have matrix_linear_eq_lem_2406 : S.polynomial_rings_lt_lem_158 a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.polynomial_rings_lt_lem_158 t * S.polynomial_rings_lt_lem_158 b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have polynomial_rings_lt_lem_106 := combinatorics_graph_le_lem_3200 matrix_linear_eq_lem_2406
  have matrix_linear_eq_zero_lem_172 : S.polynomial_rings_lt_lem_158 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_lt_hyp_1116 : 0 < S.polynomial_rings_lt_lem_158 (D t) := zero_lt_iff.mpr matrix_linear_eq_zero_lem_172
  have val_prod_le_lem_4 : S.polynomial_rings_lt_lem_158 (t * b ^ 2) < 1 := by
    by_contra IsSumExistsPred28
    have h1 : S.polynomial_rings_lt_lem_158 (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at IsSumExistsPred28 ⊢; exact le_antisymm hb2 (not_lt.mp IsSumExistsPred28)
    apply hna
    rw [hg, one_mul]
    have h_eq_hyp_986 : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [h_step_hyp_55846]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [h_eq_hyp_986, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have h_le_hyp_10762 : ∀ y : Γ, y ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (D t) → y < S.polynomial_rings_lt_lem_158 (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (D t) < 1 * S.polynomial_rings_lt_lem_158 (D t) := mul_lt_mul_of_pos_right (core_arithmetic_lt_lem_238 S) h_lt_hyp_1116
          _ = S.polynomial_rings_lt_lem_158 (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.polynomial_rings_lt_lem_158 (D e * t) ≤ S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 (D t) := h_prod_le_hyp_10 e
        _ < 1 * S.polynomial_rings_lt_lem_158 (D t) := mul_lt_mul_of_pos_right he1 h_lt_hyp_1116
        _ = S.polynomial_rings_lt_lem_158 (D t) := one_mul _
    · apply h_le_hyp_10762
      rw [map_mul, map_mul]
      calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (D a * t) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 a * (S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (D t)) :=
            mul_le_mul_right (h_prod_le_hyp_10 a) _
        _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 a ^ 2 * S.polynomial_rings_lt_lem_158 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.polynomial_rings_lt_lem_158 2 * (1 * S.polynomial_rings_lt_lem_158 (D t)) := mul_le_mul_right (mul_le_mul_left matrix_linear_eq_lem_2406 _) _
        _ = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (D t) := by rw [one_mul]
    · apply h_le_hyp_10762
      rw [map_mul, map_mul, map_mul]
      calc S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 t * S.polynomial_rings_lt_lem_158 b) * S.polynomial_rings_lt_lem_158 (D b * t) ≤
            S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 t * S.polynomial_rings_lt_lem_158 b) * (S.polynomial_rings_lt_lem_158 b * S.polynomial_rings_lt_lem_158 (D t)) := mul_le_mul_right (h_prod_le_hyp_10 b) _
        _ = S.polynomial_rings_lt_lem_158 2 * ((S.polynomial_rings_lt_lem_158 t * S.polynomial_rings_lt_lem_158 b ^ 2) * S.polynomial_rings_lt_lem_158 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.polynomial_rings_lt_lem_158 2 * (1 * S.polynomial_rings_lt_lem_158 (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [h_step_hyp_55846]; ring]
  exact Valuation.map_add_lt _ he1 val_prod_le_lem_4

end CombinatoricsGraphNs474

namespace CombinatoricsGraphNs474

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D)

theorem combinatorics_graph_eq_lem_1246 {x y : F} (hx : S.polynomial_rings_lt_lem_158 x = 1) (h : S.polynomial_rings_lt_lem_158 (x - y ^ 2) < 1) :
    S.polynomial_rings_lt_lem_158 y = 1 ∧ ∀ d, IsPolynomialRingsIffPred48 (S.w d x) = 2 * IsPolynomialRingsIffPred48 (S.w d y) := by
  have h2 : S.polynomial_rings_lt_lem_158 (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have core_arithmetic_le_lem_1694 : S.polynomial_rings_lt_lem_158 y = 1 := combinatorics_graph_lt_lem_122 (by rw [← map_pow]; exact h2)
  have sumDef_200 : y ≠ 0 := by rintro rfl; simp at core_arithmetic_le_lem_1694
  refine ⟨core_arithmetic_le_lem_1694, fun d => ?_⟩
  rw [combinatorics_graph_eq_lem_4924 S (by rw [h2]; exact h) d, map_pow,
    abs_ne_zero_lem_230 ((Valuation.ne_zero_iff _).mpr sumDef_200) 2]
  push_cast; ring

theorem combinatorics_graph_lt_lem_318 {a A g : F} (hA : S.polynomial_rings_lt_lem_158 A ≤ 1) (ha : S.polynomial_rings_lt_lem_158 a ≤ 1) (hga : S.polynomial_rings_lt_lem_158 (g - a ^ 2) < 1) :
    S.polynomial_rings_lt_lem_158 (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (combinatorics_graph_le_lem_1160 S ?_)
  rw [map_mul]
  calc S.polynomial_rings_lt_lem_158 A * S.polynomial_rings_lt_lem_158 (a - A) ≤ S.polynomial_rings_lt_lem_158 A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.polynomial_rings_lt_lem_158 A := mul_one _
    _ ≤ 1 := hA

theorem combinatorics_graph_eq_lem_2250 {B C : F} (hB : S.polynomial_rings_lt_lem_158 B ≤ 1) (hC : S.polynomial_rings_lt_lem_158 C ≤ 1) (h : S.polynomial_rings_lt_lem_158 (B ^ 2 - C ^ 2) = 1) :
    S.polynomial_rings_lt_lem_158 (B - C) = 1 := by
  apply combinatorics_graph_lt_lem_122
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine combinatorics_graph_le_lem_1160 S ?_
  rw [map_mul]
  calc S.polynomial_rings_lt_lem_158 C * S.polynomial_rings_lt_lem_158 (C - B) ≤ S.polynomial_rings_lt_lem_158 C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.polynomial_rings_lt_lem_158 C := mul_one _
    _ ≤ 1 := hC

theorem propIndicator [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : IsCombinatoricsGraphNeZeroPred S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.polynomial_rings_lt_lem_158 g = 1 → IsPolynomialRingsIffPred48 (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.polynomial_rings_lt_lem_158 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.polynomial_rings_lt_lem_158 (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (IsPolynomialRingsIffPred48 (S.w d g) < 0 → (l : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d g)) ∧ ∀ i,
      0 < IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn core_arithmetic_lt_lem_222 hc log_height_le_lem_26
  by_cases h_exists_hyp_178 : S.polynomial_rings_lt_lem_158 (D g * t) = S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (D t)
  · exact matrix_linear_prop_of_matrix_lem S X hT hg (d0 := d0) (by omega) c k l hk hl hc log_height_le_lem_26 h_exists_hyp_178
  obtain ⟨a, ha⟩ := core_arithmetic_le_of_inj_lem_6 S hT hg h_exists_hyp_178
  obtain ⟨a1, hga⟩ := combinatorics_graph_eq_lem_1246 S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have h_step_hyp_34548 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.polynomial_rings_lt_lem_158 (algebraMap K F (s i)) ≤ 1 := fun i =>
    combinatorics_graph_le_lem_3200 (by rw [← map_pow, ← h_step_hyp_34548]; exact (hc i).1)
  have matrix_linear_mem_lem_2216 : ∀ i d, IsPolynomialRingsIffPred48 (S.w d (g - algebraMap K F (c i))) =
      2 * IsPolynomialRingsIffPred48 (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := combinatorics_graph_eq_lem_4782 S hg (show IsPolynomialRingsIffPred48 (S.w d0 g) < 0 by omega) (hc i).1
    rw [h_step_hyp_34548 i] at hu ⊢
    exact (combinatorics_graph_eq_lem_1246 S hu (combinatorics_graph_lt_lem_318 S (hA1 i) a1.le ha)).2 d
  have hm : IsPolynomialRingsIffPred48 (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply combinatorics_graph_eq_lem_2250 S (hA1 i) (hA1 j)
    rw [← h_step_hyp_34548, ← h_step_hyp_34548, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := log_height_le_lem_26 d hd
    refine ⟨fun hneg => coprime_le_lem_10 hl ?_, fun i hpos => coprime_le_lem_10 (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← matrix_linear_mem_lem_2216 i d]; exact h2 i (by rw [matrix_linear_mem_lem_2216 i d]; omega)

end CombinatoricsGraphNs474

theorem CombinatoricsGraphNs474 : IsWittSubspaceNePred6 := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ log_height_le_lem_26
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ : ∃ d0, IsPolynomialRingsIffPred48 (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (CombinatoricsGraphNs474.combinatorics_graph_iff_lem_492 S hg d).mpr (h d)
    exact hnc a ha
  exact CombinatoricsGraphNs474.propIndicator S X hT k l hk hl d0 (-IsPolynomialRingsIffPred48 (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    log_height_le_lem_26

end Arithmetic2.LevelSeven
