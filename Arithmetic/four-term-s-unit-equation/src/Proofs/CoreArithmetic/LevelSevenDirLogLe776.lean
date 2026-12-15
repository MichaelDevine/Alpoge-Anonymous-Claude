import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticDirNs

theorem log_le_lem_776 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : matrixLinearDef_900 a ≤ matrixLinearDef_900 b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [matrixLinearDef_900, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem log_le_lem_870 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : IsPolynomialRingsIffPred48 a = 0) (hb' : IsPolynomialRingsIffPred48 b = 0)
    (h : matrixLinearDef_900 a ≤ matrixLinearDef_900 b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [matrixLinearDef_900, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [IsPolynomialRingsIffPred48, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [IsPolynomialRingsIffPred48, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : CoreArithmeticNs212 2 K F D) (d : S.Dir)

theorem core_arithmetic_ne_zero_lem_182 {x y : F} (h : S.w d x ≤ S.w d y) : S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := log_le_lem_776 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact log_le_lem_870 ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hx) ((S.polynomial_rings_lt_lem_158).ne_zero_iff.mpr hy) (S.prop_fld_810 x) (S.prop_fld_810 y) h1

theorem core_arithmetic_le_lem_2618 {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 c * max (S.polynomial_rings_lt_lem_158 a) (S.polynomial_rings_lt_lem_158 b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := core_arithmetic_ne_zero_lem_182 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := core_arithmetic_ne_zero_lem_182 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem core_arithmetic_prop_lem_2910 {δ q : F → F} (h : CombinatoricsGraphStruct30 (S.w d) δ q) : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact core_arithmetic_ne_zero_lem_182 S d h1
  add g g' := core_arithmetic_le_lem_2618 S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := core_arithmetic_ne_zero_lem_182 S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end CoreArithmeticDirNs

namespace CoreArithmeticDirNs

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 : F → F) (φ : F)

omit [CharZero F] in
theorem polynomial_rings_le_lem_14 : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem core_arithmetic_lt_lem : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (h_step_hyp_59176 g - δ0 g - φ * D g) / 2

def mvpolyPolyDef_720 (g : F) : F := witt_subspace_eq_lem_336 g - q0 g - r D δ0 h_step_hyp_59176 φ g ^ 2

theorem convex_measure_le_lem_906 (g : F) : h_step_hyp_59176 g = δ0 g + φ * D g + 2 * r D δ0 h_step_hyp_59176 φ g := by
  unfold r; ring

variable {D v δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ}
variable (hc : ∀ g, v (h_step_hyp_59176 g - δ0 g - φ * D g) ≤ v 2 * v g) (linear_recurrence_eq_lem_96 : CombinatoricsGraphStruct30 v δ0 q0)
  (f1 : CombinatoricsGraphStruct30 v h_step_hyp_59176 witt_subspace_eq_lem_336) (a0 : ConvexMeasureNs14 2 v δ0)
include hc

theorem card_le_of_matrix_lem (g : F) : v (r D δ0 h_step_hyp_59176 φ g) ≤ v g := by
  have e : h_step_hyp_59176 g - δ0 g - φ * D g = 2 * r D δ0 h_step_hyp_59176 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (core_arithmetic_lt_lem v)).mp h

include linear_recurrence_eq_lem_96 f1

theorem convex_measure_le_lem_1936 (x : F) : v (mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ x) ≤ v x ^ 2 := by
  unfold mvpolyPolyDef_720
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (linear_recurrence_eq_lem_96.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (card_le_of_matrix_lem hc x) 2

include a0

theorem core_arithmetic_le_lem_4760 (x y : F) :
    v (mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ (x + y) - mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ x - mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have h_ne_zero_hyp_1368 := linear_recurrence_eq_lem_96.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ (x + y) - mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ x - mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ y =
      (witt_subspace_eq_lem_336 (x + y) - witt_subspace_eq_lem_336 x - witt_subspace_eq_lem_336 y - x * y - ((h_step_hyp_59176 (x + y) - h_step_hyp_59176 x - h_step_hyp_59176 y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) -
      2 * (r D δ0 h_step_hyp_59176 φ x * r D δ0 h_step_hyp_59176 φ y) -
      2 * ((r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) * r D δ0 h_step_hyp_59176 φ x) -
      2 * ((r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) * r D δ0 h_step_hyp_59176 φ y) := by
    rw [convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ (x + y), convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ x, convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ y, map_add D x y]
    unfold mvpolyPolyDef_720; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have h_step_hyp_37832 := (card_le_of_matrix_lem hc x).trans hx
  have h_le_hyp_2508 := (card_le_of_matrix_lem hc y).trans hy
  have hRs := (card_le_of_matrix_lem hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs h_step_hyp_37832) h_le_hyp_2508
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 h_step_hyp_59176 φ x * r D δ0 h_step_hyp_59176 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' h_step_hyp_37832 h_le_hyp_2508)
  have h5 : v (2 * ((r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) * r D δ0 h_step_hyp_59176 φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_step_hyp_37832)
  have core_arithmetic_eq_lem_23628 : v (2 * ((r D δ0 h_step_hyp_59176 φ (x + y) - r D δ0 h_step_hyp_59176 φ x - r D δ0 h_step_hyp_59176 φ y) * r D δ0 h_step_hyp_59176 φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX h_le_hyp_2508)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_ne_zero_hyp_1368) h3) h4) h5) core_arithmetic_eq_lem_23628

theorem coeff_eq_lem_698 (x y : F) :
    v (mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ (x * y) - x ^ 2 * mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ y -
      y ^ 2 * mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have h_ne_zero_hyp_1368 := linear_recurrence_eq_lem_96.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ (x * y) - x ^ 2 * mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ y -
      y ^ 2 * mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ x =
      (witt_subspace_eq_lem_336 (x * y) - x ^ 2 * witt_subspace_eq_lem_336 y - y ^ 2 * witt_subspace_eq_lem_336 x - ((h_step_hyp_59176 (x * y) - x * h_step_hyp_59176 y - y * h_step_hyp_59176 x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) -
      2 * ((x * y) * (r D δ0 h_step_hyp_59176 φ x * r D δ0 h_step_hyp_59176 φ y)) -
      2 * ((r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) *
        (x * r D δ0 h_step_hyp_59176 φ y)) -
      2 * ((r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) *
        (y * r D δ0 h_step_hyp_59176 φ x)) := by
    rw [convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ (x * y), convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ x, convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold mvpolyPolyDef_720; ring
  rw [e]
  have h_step_hyp_37832 := card_le_of_matrix_lem hc x
  have h_le_hyp_2508 := card_le_of_matrix_lem hc y
  have hxy : v (x * r D δ0 h_step_hyp_59176 φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl h_le_hyp_2508
  have hyx : v (y * r D δ0 h_step_hyp_59176 φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl h_step_hyp_37832
  have hRs : v (r D δ0 h_step_hyp_59176 φ (x * y)) ≤ v x * v y := (card_le_of_matrix_lem hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 h_step_hyp_59176 φ x * r D δ0 h_step_hyp_59176 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h_step_hyp_37832 h_le_hyp_2508))
  have h5 : v (2 * ((r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) *
      (x * r D δ0 h_step_hyp_59176 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have core_arithmetic_eq_lem_23628 : v (2 * ((r D δ0 h_step_hyp_59176 φ (x * y) - x * r D δ0 h_step_hyp_59176 φ y - y * r D δ0 h_step_hyp_59176 φ x) *
      (y * r D δ0 h_step_hyp_59176 φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 h_ne_zero_hyp_1368) h3) h4) h5) core_arithmetic_eq_lem_23628

end Core

end CoreArithmeticDirNs

namespace CoreArithmeticDirNs

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem matrix_linear_le_lem_1358 {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem val_le_lem_70 {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem core_arithmetic_le_lem_6572 (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem core_arithmetic_lt_lem_330 (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (matrix_linear_le_lem_250 : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : IsCombinatoricsGraphExistsPred26 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include matrix_linear_le_lem_250 hmul hle ht hB

theorem sum_eq_lem_20 (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, h_step_hyp_55846⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [h_step_hyp_55846]; ring
  rw [← h_step_hyp_55846] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have matrix_linear_eq_lem_6442 : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl matrix_linear_eq_lem_6442)
  have core_arithmetic_eq_lem_15176 := ht.2.1 a b
  rw [core_arithmetic_eq_lem_15176] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have val_prod_le_lem_4 : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have matrix_linear_eq_lem_2406 : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have h_step_hyp_5998 : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact val_prod_le_lem_4
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [core_arithmetic_eq_lem_15176]; exact max_le ha val_prod_le_lem_4
  have CoreArithmeticNs3744 : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he matrix_linear_eq_lem_6442
  have E2 := (matrix_linear_le_lem_250 (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 matrix_linear_eq_lem_6442) 2))
  have PolynomialRingsNs606 := (matrix_linear_le_lem_250 (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le matrix_linear_eq_lem_2406 h_step_hyp_5998) 2))
  have CoreArithmeticNs2568 : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    core_arithmetic_lt_lem_330 _ matrix_linear_eq_lem_2406 ((hle a).trans ha)
  have ArtinGaloisNs896 := hmul a a
  rw [← sq a, ← sq (v a)] at ArtinGaloisNs896
  have h_eq_hyp_3542 := ArtinGaloisNs896.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine core_arithmetic_lt_lem_330 _ h_step_hyp_5998 ((matrix_linear_le_lem_1358 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans h_step_hyp_5998)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' val_prod_le_lem_4 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have h_eq_hyp_2642 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' val_prod_le_lem_4 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le CoreArithmeticNs3744 E2) PolynomialRingsNs606) CoreArithmeticNs2568) h_eq_hyp_3542) E6) E7) h_eq_hyp_2642
  obtain ⟨Z, h_step_hyp_40460⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have h_eq_hyp_986 : D g = b ^ 2 * D t + Z := by
    rw [h_step_hyp_40460, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have core_arithmetic_eq_lem_21894 : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have IsConvexMeasureExistsPred82 : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [h_step_hyp_40460]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (matrix_linear_le_lem_1358 le_rfl (matrix_linear_le_lem_1358 le_rfl (core_arithmetic_eq_lem_21894 a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact matrix_linear_le_lem_1358 le_rfl (matrix_linear_le_lem_1358 matrix_linear_eq_lem_2406 le_rfl)
    · refine (matrix_linear_le_lem_1358 le_rfl (matrix_linear_le_lem_1358 le_rfl (core_arithmetic_eq_lem_21894 b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact matrix_linear_le_lem_1358 le_rfl (matrix_linear_le_lem_1358 h_step_hyp_5998 le_rfl)
    · refine (core_arithmetic_eq_lem_21894 e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have h_tendsto_hyp_58 : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [h_eq_hyp_986]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (matrix_linear_le_lem_1358 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (matrix_linear_le_lem_1358 h_tendsto_hyp_58 le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (matrix_linear_le_lem_1358 (matrix_linear_le_lem_1358 h_step_hyp_5998 IsConvexMeasureExistsPred82) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (core_arithmetic_le_lem_6572 _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (matrix_linear_le_lem_1358 h_tendsto_hyp_58 le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (val_le_lem_70 2 IsConvexMeasureExistsPred82).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (core_arithmetic_le_lem_6572 _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end CoreArithmeticDirNs

namespace CoreArithmeticDirNs

section PolynomialRingsNs232
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 : F → F} {φ : F}
  (hc : ∀ g, v (h_step_hyp_59176 g - δ0 g - φ * D g) ≤ v 2 * v g) (linear_recurrence_eq_lem_96 : CombinatoricsGraphStruct30 v δ0 q0)
  (f1 : CombinatoricsGraphStruct30 v h_step_hyp_59176 witt_subspace_eq_lem_336) (a0 : ConvexMeasureNs14 2 v δ0) {t : F} (ht : IsCombinatoricsGraphExistsPred26 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (h_step_hyp_24056 : D t ≠ 0)
include hc linear_recurrence_eq_lem_96 f1 a0 ht hB h_step_hyp_24056

theorem core_arithmetic_le_lem_3372 {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (sum_eq_lem_32 D h_step_hyp_59176 witt_subspace_eq_lem_336 g h - sum_eq_lem_32 D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have artin_galois_eq_lem_4406 := sum_eq_lem_20 (mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ) (core_arithmetic_le_lem_4760 hc linear_recurrence_eq_lem_96 f1 a0) (coeff_eq_lem_698 hc linear_recurrence_eq_lem_96 f1 a0)
    (convex_measure_le_lem_1936 hc linear_recurrence_eq_lem_96 f1) ht hB
  have polynomial_rings_eq_lem_774 : ∀ z, witt_subspace_eq_lem_336 z = q0 z + mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ z + r D δ0 h_step_hyp_59176 φ z ^ 2 := fun z => by
    unfold mvpolyPolyDef_720; ring
  have core_arithmetic_eq_lem_3242 : ∀ z, h_step_hyp_59176 z = δ0 z + φ * D z + 2 * r D δ0 h_step_hyp_59176 φ z := convex_measure_le_lem_906 D δ0 h_step_hyp_59176 φ
  have h_mem_hyp_1354 := convex_measure_le_lem_1936 hc linear_recurrence_eq_lem_96 f1
  have hR := card_le_of_matrix_lem hc
  generalize mvpolyPolyDef_720 D δ0 h_step_hyp_59176 q0 witt_subspace_eq_lem_336 φ = T at artin_galois_eq_lem_4406 polynomial_rings_eq_lem_774 h_mem_hyp_1354
  generalize r D δ0 h_step_hyp_59176 φ = R at polynomial_rings_eq_lem_774 core_arithmetic_eq_lem_3242 hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 h_step_hyp_24056))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := artin_galois_eq_lem_4406 z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (combinatoricsGraphDef_306 D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have h_step_hyp_46588 : v (artinGaloisDef_26 D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_10100 : v (artinGaloisDef_26 D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : sum_eq_lem_32 D h_step_hyp_59176 witt_subspace_eq_lem_336 g h - sum_eq_lem_32 D δ0 q0 g h =
      2 * (combinatoricsGraphDef_306 D δ0 g h * (R g / g * artinGaloisDef_26 D h - R h / h * artinGaloisDef_26 D g)) +
      2 * ((R g / g) ^ 2 * artinGaloisDef_26 D h ^ 2 + (R h / h) ^ 2 * artinGaloisDef_26 D g ^ 2 -
        (R g / g * (R h / h)) * (artinGaloisDef_26 D g * artinGaloisDef_26 D h)) +
      2 * ((T t / D t ^ 2 * artinGaloisDef_26 D h ^ 2) * artinGaloisDef_26 D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * artinGaloisDef_26 D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * artinGaloisDef_26 D g ^ 2 := by
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26]
    rw [core_arithmetic_eq_lem_3242 g, core_arithmetic_eq_lem_3242 h, polynomial_rings_eq_lem_774 g, polynomial_rings_eq_lem_774 h]
    ring
  rw [eq]
  have hL : v (R g / g * artinGaloisDef_26 D h - R h / h * artinGaloisDef_26 D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans h_le_hyp_10100)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans h_step_hyp_46588)
  have T1 := core_arithmetic_lt_lem_330 _ hj hL
  have MatrixLinearNs352 : v (2 * ((R g / g) ^ 2 * artinGaloisDef_26 D h ^ 2 + (R h / h) ^ 2 * artinGaloisDef_26 D g ^ 2 -
      (R g / g * (R h / h)) * (artinGaloisDef_26 D g * artinGaloisDef_26 D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' h_le_hyp_10100 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' h_step_hyp_46588 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' h_step_hyp_46588 h_le_hyp_10100
  have hC : v (T t / D t ^ 2 * artinGaloisDef_26 D h ^ 2) ≤ 1 := by
    rw [artinGaloisDef_26, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 h_step_hyp_24056) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          matrix_linear_le_lem_1358 ((h_mem_hyp_1354 t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := val_le_lem_70 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have PolynomialRingsNs1402 : v (2 * ((T t / D t ^ 2 * artinGaloisDef_26 D h ^ 2) * artinGaloisDef_26 D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' h_step_hyp_46588 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have PolynomialRingsNs736 : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * artinGaloisDef_26 D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' h_le_hyp_10100 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * artinGaloisDef_26 D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' h_step_hyp_46588 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 MatrixLinearNs352) PolynomialRingsNs1402) PolynomialRingsNs736) T5

end PolynomialRingsNs232

end CoreArithmeticDirNs

theorem CoreArithmeticDirNs : IsWittSubspaceNeZeroPred34 := by
  intro K F _ _ _ _ _ D u hu S q0 q hb core_arithmetic_eq_zero_lem_46 hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have h_step_hyp_24056 : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.core_arithmetic_exists_lem_1016
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.polynomial_rings_lt_lem_158).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact Arithmetic2.LevelSeven.CoreArithmeticDirNs.core_arithmetic_le_lem_3372 hφ core_arithmetic_eq_zero_lem_46 (Arithmetic2.LevelSeven.CoreArithmeticDirNs.core_arithmetic_prop_lem_2910 S d (hf d)) S.matrix_linear_eq_lem_1908
    ht.1 ht.2 h_step_hyp_24056 hg hh

end Arithmetic2.LevelSeven
