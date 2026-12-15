import Proofs.CoreArithmetic.LevelSevenCoreArithmeticNs2976

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304
open Classical

namespace CoreArithmeticNs3398

theorem artin_galois_ne_zero_lem_252 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem matrix_linear_eq_zero_lem_1342 {t : F} (ht : Odd (IsPolynomialRingsIffPred48 (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have matrix_linear_exists_lem_1318 : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [IsPolynomialRingsIffPred48] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg IsPolynomialRingsIffPred48 h
  rw [pow_two, pow_two, artin_galois_ne_zero_lem_252 ha' ha', artin_galois_ne_zero_lem_252 matrix_linear_exists_lem_1318 (mul_ne_zero hb' hb'), artin_galois_ne_zero_lem_252 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem complexAnalyticDef_6 {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem polynomial_rings_le_lem_1686 {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem abelian_heights_eq_lem_2888 {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem core_arithmetic_le_lem_426 {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem log_le_lem_14 {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def CoreArithmeticNs3798 (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem CoreArithmeticNs3798.add {r x y : F} (hx : CoreArithmeticNs3798 w r x) (hy : CoreArithmeticNs3798 w r y) : CoreArithmeticNs3798 w r (x + y) := by
  unfold CoreArithmeticNs3798 at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_14 {r x : F} (hx : CoreArithmeticNs3798 w r x) : CoreArithmeticNs3798 w r (-x) := by
  unfold CoreArithmeticNs3798 at *; rwa [neg_sq]

theorem CoreArithmeticNs3798.core_arithmetic_prop_lem_12 {r x y : F} (hx : CoreArithmeticNs3798 w r x) (hy : CoreArithmeticNs3798 w r y) : CoreArithmeticNs3798 w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.mvpoly_poly_eq_lem_14

theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_20 {r : F} : CoreArithmeticNs3798 w r 0 := by
  unfold CoreArithmeticNs3798; simp

theorem CoreArithmeticNs3798.congr {r x y : F} (hx : CoreArithmeticNs3798 w r x) (h : x = y) : CoreArithmeticNs3798 w r y := h ▸ hx

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure MatrixLinearNs104 : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def CoreArithmeticNs518 (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem MatrixLinearNs104.polynomial_rings_le_lem_14 (H : MatrixLinearNs104 w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem MatrixLinearNs104.matrixLinearDef_886 (H : MatrixLinearNs104 w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.polynomial_rings_le_lem_14 h).trans (by rw [map_one, one_mul])

theorem MatrixLinearNs104.det_eq_lem_278 (H : MatrixLinearNs104 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem MatrixLinearNs104.core_arithmetic_le_lem_5014 (H : MatrixLinearNs104 w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem MatrixLinearNs104.core_arithmetic_le_lem_5866 (H : MatrixLinearNs104 w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.core_arithmetic_le_lem_5014 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem MatrixLinearNs104.convexMeasureDef_40 (H : MatrixLinearNs104 w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem MatrixLinearNs104.coreArithmeticDef_660 (H : MatrixLinearNs104 w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem MatrixLinearNs104.core_arithmetic_le_lem_4300 (H : MatrixLinearNs104 w δ) {r g A B C : F} (hd : CoreArithmeticNs518 w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.matrixLinearDef_886 hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := log_le_lem_14 hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.det_eq_lem_278 (H.convexMeasureDef_40 hAB h2C)
  · exact H.det_eq_lem_278 (H.convexMeasureDef_40 hA hB)
  · exact H.det_eq_lem_278 ((H.core_arithmetic_le_lem_5866 A).trans (complexAnalyticDef_6 le_rfl hA))
  · exact H.det_eq_lem_278 ((H.core_arithmetic_le_lem_5014 t (B ^ 2)).trans (complexAnalyticDef_6 le_rfl hB))
  · exact H.det_eq_lem_278 ((complexAnalyticDef_6 (le_refl (w t)) (H.core_arithmetic_le_lem_5866 B)).trans (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 le_rfl hB) (by ring) rfl))
  · exact H.det_eq_lem_278 ((H.core_arithmetic_le_lem_5014 2 C).trans (complexAnalyticDef_6 le_rfl h2C))
  · exact H.det_eq_lem_278 ((complexAnalyticDef_6 (le_refl (w C)) H.coreArithmeticDef_660).trans (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 le_rfl h2C) (by ring) rfl))

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem MatrixLinearNs104.core_arithmetic_eq_lem_888 (H : MatrixLinearNs104 w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : CoreArithmeticNs3798 w r (2 * x) := by
  have := complexAnalyticDef_6 (le_refl (w 2)) (H.matrixLinearDef_886 h)
  unfold CoreArithmeticNs3798; exact polynomial_rings_le_lem_1686 this (by ring) rfl

theorem core_arithmetic_le_lem_1658 {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : CoreArithmeticNs3798 w r x := h

theorem MatrixLinearNs104.core_arithmetic_prop_lem_3536 (H : MatrixLinearNs104 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := core_arithmetic_le_lem_426 (complexAnalyticDef_6 (le_refl (w k)) (H.core_arithmetic_le_lem_5014 x y))
  have h2 := H.core_arithmetic_eq_lem_888 h
  unfold CoreArithmeticNs3798 at *; exact h1.trans (polynomial_rings_le_lem_1686 h2 (by ring) rfl)

theorem MatrixLinearNs104.core_arithmetic_prop_lem_384 (H : MatrixLinearNs104 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := complexAnalyticDef_6 (le_refl (w k)) (H.core_arithmetic_le_lem_5014 x y)
  have h2 := core_arithmetic_le_lem_426 (H.det_eq_lem_278 (polynomial_rings_le_lem_1686 h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold CoreArithmeticNs3798; exact h2.trans h

theorem MatrixLinearNs104.core_arithmetic_prop_lem_460 (H : MatrixLinearNs104 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := complexAnalyticDef_6 (le_refl (w k)) (H.core_arithmetic_le_lem_5866 x)
  have h2 := core_arithmetic_le_lem_426 (H.det_eq_lem_278 (polynomial_rings_le_lem_1686 h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold CoreArithmeticNs3798; exact h2.trans h

theorem MatrixLinearNs104.core_arithmetic_prop_lem_2524 (H : MatrixLinearNs104 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ 2 - 2) / 2) := by
  have h1 := complexAnalyticDef_6 (le_refl (w k)) H.coreArithmeticDef_660
  have h2 := core_arithmetic_le_lem_426 (H.det_eq_lem_278 (polynomial_rings_le_lem_1686 h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.core_arithmetic_eq_lem_888 h
  unfold CoreArithmeticNs3798 at *; exact h2.trans h3

theorem val_exists_lem_2 (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem MatrixLinearNs104.core_arithmetic_prop_lem_2130 (H : MatrixLinearNs104 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : CoreArithmeticNs3798 w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, core_arithmetic_eq_lem_9086, hs⟩ := val_exists_lem_2 (w := w) x y
  have h1 := core_arithmetic_le_lem_426 (complexAnalyticDef_6 (le_refl (w k)) (H.convexMeasureDef_40 hxs core_arithmetic_eq_lem_9086))
  have matrix_linear_exists_of_surj_lem : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.core_arithmetic_eq_lem_888 matrix_linear_exists_of_surj_lem
  unfold CoreArithmeticNs3798 at *; exact h1.trans (polynomial_rings_le_lem_1686 h2 (by ring) rfl)

theorem MatrixLinearNs104.core_arithmetic_prop_lem_2402 (H : MatrixLinearNs104 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : CoreArithmeticNs3798 w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, core_arithmetic_eq_lem_9086, hs⟩ := val_exists_lem_2 (w := w) x y
  have h1 := complexAnalyticDef_6 (le_refl (w k)) (H.convexMeasureDef_40 hxs core_arithmetic_eq_lem_9086)
  have h2 := core_arithmetic_le_lem_426 (H.det_eq_lem_278 (polynomial_rings_le_lem_1686 h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have matrix_linear_exists_of_surj_lem : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold CoreArithmeticNs3798; exact h2.trans matrix_linear_exists_of_surj_lem

theorem CoreArithmeticNs3798.le (H : MatrixLinearNs104 w δ) {r x : F} (h : CoreArithmeticNs3798 w r x) : w x ≤ w r :=
  abelian_heights_eq_lem_2888 (h.trans (H.matrixLinearDef_886 le_rfl))

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem MatrixLinearNs104.drop (H : MatrixLinearNs104 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.matrixLinearDef_886 le_rfl)

theorem MatrixLinearNs104.abelian_heights_le_lem (H : MatrixLinearNs104 w δ) (ht : Odd (IsPolynomialRingsIffPred48 (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := matrix_linear_eq_zero_lem_1342 ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (complexAnalyticDef_6 h h).trans (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have h_eq_hyp_8490 : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right h_eq_hyp_8490 (zero_lt_iff.mpr h0)).trans
      (polynomial_rings_le_lem_1686 (H.matrixLinearDef_886 (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (complexAnalyticDef_6 le_rfl hD)
    · exact key (A * α) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hB hβ) (by ring) rfl) h

theorem MatrixLinearNs104.matrix_linear_eq_of_mvpoly_poly_lem_8 [CharZero F] (H : MatrixLinearNs104 w δ) (ht : Odd (IsPolynomialRingsIffPred48 (w t))) {r g A B C A' B' C' : F}
    (h1 : CoreArithmeticNs518 w t r g A B C) (h2 : CoreArithmeticNs518 w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have core_arithmetic_eq_lem_3242 : CoreArithmeticNs518 w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.abelian_heights_le_lem ht he hA hB hD
  have h_step_hyp_15150 : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA hα) (by ring) (by ring))
  have h_le_hyp_1734 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hα) rfl (by ring))
  have h_le_hyp_1730 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hβ) rfl (by ring))
  have hU : CoreArithmeticNs3798 w r (2 * (A * α) + α ^ 2) := (H.core_arithmetic_eq_lem_888 h_step_hyp_15150).add hα2
  have hW : CoreArithmeticNs3798 w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.core_arithmetic_eq_lem_888 h_le_hyp_1734).add h_le_hyp_1730).congr (by ring)
  have val_fld_4958 : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := log_le_lem_14 (complexAnalyticDef_6 le_rfl (abelian_heights_eq_lem_2888 h_step_hyp_15150)) hα
  have val_fld_3716 : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    polynomial_rings_le_lem_1686 (log_le_lem_14 (complexAnalyticDef_6 le_rfl (abelian_heights_eq_lem_2888 h_le_hyp_1734)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : CoreArithmeticNs3798 w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine CoreArithmeticNs3798.add ?_ ?_
    · exact core_arithmetic_le_lem_1658 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA hα) (by ring) (by ring))
    · exact core_arithmetic_le_lem_1658 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hB hβ) (by ring) (by ring))
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA' hA) (by ring) (by ring))
        (H.drop (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA' hα) (by ring) (by ring)))
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hB' hB) (by ring) (by ring))
        (H.drop (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hB' hβ) (by ring) (by ring)))
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hC') (by ring) rfl) (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hD) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_384 (polynomial_rings_le_lem_1686 (H.core_arithmetic_eq_lem_888 (core_arithmetic_le_lem_426 hD)) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2524 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hD) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2402 (polynomial_rings_le_lem_1686 hU (by ring) rfl) (polynomial_rings_le_lem_1686 hW (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_3536 (polynomial_rings_le_lem_1686 h_step_hyp_15150 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2524 h_step_hyp_15150
    · exact H.core_arithmetic_prop_lem_384 (polynomial_rings_le_lem_1686 (H.core_arithmetic_eq_lem_888 h_step_hyp_15150) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2402 (polynomial_rings_le_lem_1686 (H.core_arithmetic_eq_lem_888 h_step_hyp_15150) (by ring) rfl) (polynomial_rings_le_lem_1686 hα2 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_460 (polynomial_rings_le_lem_1686 hα2 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_384 (polynomial_rings_le_lem_1686 hW (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_3536 (polynomial_rings_le_lem_1686 h_le_hyp_1734 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2524 (polynomial_rings_le_lem_1686 h_le_hyp_1734 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_384 (polynomial_rings_le_lem_1686 (H.core_arithmetic_eq_lem_888 h_le_hyp_1734) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2402 (polynomial_rings_le_lem_1686 (H.core_arithmetic_eq_lem_888 h_le_hyp_1734) (by ring) rfl) (polynomial_rings_le_lem_1686 h_le_hyp_1730 (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_460 (polynomial_rings_le_lem_1686 h_le_hyp_1730 (by ring) rfl)
  have hX1 := H.core_arithmetic_le_lem_4300 core_arithmetic_eq_lem_3242
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 ?_ ?_) ?_) hX) ?_
  · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hA val_fld_3716) rfl (by ring)
  · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 val_fld_4958 hB) rfl (by ring)
  · exact H.drop (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 val_fld_4958 val_fld_3716) rfl (by ring))
  · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (le_refl (w 2)) hX1) (CoreArithmeticNs3798.le H hX)) rfl (by ring)

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem CoreArithmeticNs518.mono {s r g A B C : F} (h : CoreArithmeticNs518 w t s g A B C) (hs : w s ≤ w r) : CoreArithmeticNs518 w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem MatrixLinearNs104.core_arithmetic_prop_lem_580 (H : MatrixLinearNs104 w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : CoreArithmeticNs3798 w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.core_arithmetic_prop_lem_2130 hx hy; rwa [sub_add_cancel] at this

theorem MatrixLinearNs104.core_arithmetic_prop_lem_1388 (H : MatrixLinearNs104 w δ) {r g h a b c a' b' c' : F} (hg : CoreArithmeticNs518 w t r g a b c)
    (hh : CoreArithmeticNs518 w t r h a' b' c') :
    CoreArithmeticNs518 w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have prop_fld_1970 : w (a * a') ≤ w r := abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 ha ha') (by ring) (by ring))
  have h_ne_zero_hyp_1932 : w (t * (b * b')) ≤ w r := abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact polynomial_rings_le_lem_1686 (log_le_lem_14 (log_le_lem_14 ha ha') (H.matrixLinearDef_886 prop_fld_1970)) (by ring) rfl
  · exact polynomial_rings_le_lem_1686 (log_le_lem_14 (log_le_lem_14 hb hb') (H.matrixLinearDef_886 h_ne_zero_hyp_1932)) (by ring) rfl
  · exact Valuation.map_sub_le w (log_le_lem_14 hc hc') (log_le_lem_14 prop_fld_1970 h_ne_zero_hyp_1932)

theorem MatrixLinearNs104.core_arithmetic_le_lem_6304 [CharZero F] (H : MatrixLinearNs104 w δ) {r g h a b c a' b' c' : F} (hg : CoreArithmeticNs518 w t r g a b c)
    (hh : CoreArithmeticNs518 w t r h a' b' c') (hgr : w g ≤ w r) (h_mem_hyp_936 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.core_arithmetic_prop_lem_1388 hg hh
  have h_eq_hyp_3916 := H.core_arithmetic_le_lem_4300 hg
  have h_step_hyp_25070 := H.core_arithmetic_le_lem_4300 hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.det_eq_lem_278 (H.convexMeasureDef_40 hgr h_mem_hyp_936)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have prop_fld_1970 : w (a * a') ≤ w r := abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 ha ha') (by ring) (by ring))
  have h_ne_zero_hyp_1932 : w (t * (b * b')) ≤ w r := abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := log_le_lem_14 prop_fld_1970 h_ne_zero_hyp_1932
  set CombinatoricsGraphNs270 := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set h_step_hyp_10336 := X δ t g a b c
  set abelianHeightsDef_156 := X δ t h a' b' c'
  have IsConvexMeasureExistsPred82 : CoreArithmeticNs3798 w r (CombinatoricsGraphNs270 - (h_step_hyp_10336 + abelianHeightsDef_156 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : CombinatoricsGraphNs270 - (h_step_hyp_10336 + abelianHeightsDef_156 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [CombinatoricsGraphNs270, h_step_hyp_10336, abelianHeightsDef_156, X]; ring
    rw [e]
    repeat' refine CoreArithmeticNs3798.add ?_ ?_
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hAs ha) (by ring) (by ring)) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hAs ha') (by ring) (by ring))
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hBs hb) (by ring) (by ring)) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hBs hb') (by ring) (by ring))
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hc) (by ring) rfl) (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hc') (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_580 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hCs) (by ring) rfl) (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 hP) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_2130 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 prop_fld_1970) (by ring) rfl) (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 h_ne_zero_hyp_1932) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_3536 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 prop_fld_1970) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_3536 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 h_ne_zero_hyp_1932) (by ring) rfl)
    · exact H.core_arithmetic_prop_lem_3536 (polynomial_rings_le_lem_1686 (core_arithmetic_le_lem_426 h_ne_zero_hyp_1932) (by ring) rfl)
  have hY : w (h_step_hyp_10336 + abelianHeightsDef_156 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := log_le_lem_14
      (log_le_lem_14 (log_le_lem_14 h_eq_hyp_3916 h_step_hyp_25070) hE) hP
  have val_fld_588 := CoreArithmeticNs3798.le H IsConvexMeasureExistsPred82
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + CombinatoricsGraphNs270 ^ 2) - (a ^
          2 * t * b ^ 2 + h_step_hyp_10336 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + abelianHeightsDef_156 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + CombinatoricsGraphNs270 ^ 2) - (a ^ 2 * t * b ^ 2 + h_step_hyp_10336 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + abelianHeightsDef_156 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (CombinatoricsGraphNs270 - (h_step_hyp_10336 + abelianHeightsDef_156 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((h_step_hyp_10336 + abelianHeightsDef_156 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (CombinatoricsGraphNs270 - (h_step_hyp_10336 + abelianHeightsDef_156 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (h_step_hyp_10336 * abelianHeightsDef_156 + h_step_hyp_10336 * ((δ (g + h) - δ g - δ h) / 2) + h_step_hyp_10336 * (a * a' + t * (b * b')) + abelianHeightsDef_156 * ((δ (g
          + h) - δ g - δ h) / 2) + abelianHeightsDef_156 * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have h_eq_hyp_2206 : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hx hy) rfl (by ring)
  have h_step_hyp_7290 : w (a ^ 2 + t * b ^ 2) ≤ w r := log_le_lem_14 ha hb
  have h_step_hyp_7696 : w (a' ^ 2 + t * b' ^ 2) ≤ w r := log_le_lem_14 ha' hb'
  refine log_le_lem_14 (log_le_lem_14 (log_le_lem_14 IsConvexMeasureExistsPred82 ?_) ?_) ?_
  · exact complexAnalyticDef_6 le_rfl (h_eq_hyp_2206 hY val_fld_588)
  · refine complexAnalyticDef_6 le_rfl ?_
    refine log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 ?_ ?_) ?_) ?_) ?_) ?_ <;> exact h_eq_hyp_2206 ‹_› ‹_›
  · refine complexAnalyticDef_6 le_rfl ?_
    have h_step_hyp_43660 : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) (complexAnalyticDef_6 hb hb')) (by ring) (by ring))
    have h_eq_hyp_4504 : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 ha' ha') (complexAnalyticDef_6 hb hb')) (by ring) (by ring))
    have h_lt_hyp_1894 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := polynomial_rings_le_lem_1686 (h_eq_hyp_2206 prop_fld_1970 hb) (by ring) rfl
    have h_eq_hyp_3872 : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := polynomial_rings_le_lem_1686 (h_eq_hyp_2206 prop_fld_1970 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 h_step_hyp_43660 h_lt_hyp_1894) ?_) h_eq_hyp_3872) h_eq_hyp_4504) (h_eq_hyp_2206 hc h_step_hyp_7696)) (h_eq_hyp_2206 hc' h_step_hyp_7290)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact log_le_lem_14 H.polynomial_rings_le_lem_14 le_rfl
      exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 h3 (h_eq_hyp_2206 prop_fld_1970 h_ne_zero_hyp_1932)) rfl (one_mul _)
    · exact H.matrixLinearDef_886 (h_eq_hyp_2206 hc hc')

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem combinatorics_graph_le_lem_14 {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem MatrixLinearNs104.core_arithmetic_prop_lem_564 (H : MatrixLinearNs104 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := core_arithmetic_le_lem_426 (complexAnalyticDef_6 (le_refl (w k)) (H.core_arithmetic_le_lem_5866 x))
  have h2 := H.core_arithmetic_eq_lem_888 h
  unfold CoreArithmeticNs3798 at *; exact h1.trans (polynomial_rings_le_lem_1686 h2 (by ring) rfl)

theorem MatrixLinearNs104.core_arithmetic_prop_lem_1760 (H : MatrixLinearNs104 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    CoreArithmeticNs3798 w r (k * (δ 2 - 2)) := by
  have h1 := core_arithmetic_le_lem_426 (complexAnalyticDef_6 (le_refl (w k)) H.coreArithmeticDef_660)
  have h2 := H.core_arithmetic_eq_lem_888 h
  unfold CoreArithmeticNs3798 at *; exact h1.trans (polynomial_rings_le_lem_1686 (H.matrixLinearDef_886 (H.matrixLinearDef_886 h2)) (by ring) rfl)


theorem core_arithmetic_prop_lem_1694 {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have log_sum_prod_exists_lem : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have abelian_heights_eq_lem_2914 : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have val_fld_1812 : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have val_fld_5106 : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have val_fld_2816 : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have val_fld_4138 : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have val_fld_5732 : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have val_fld_3294 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact polynomial_rings_le_lem_1686 (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14
        (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 m0 m1) (combinatorics_graph_le_lem_14 log_sum_prod_exists_lem)) (combinatorics_graph_le_lem_14 log_sum_prod_exists_lem)) (combinatorics_graph_le_lem_14 abelian_heights_eq_lem_2914)) (combinatorics_graph_le_lem_14 abelian_heights_eq_lem_2914)) (combinatorics_graph_le_lem_14
        val_fld_1812)) (combinatorics_graph_le_lem_14 val_fld_1812)) (combinatorics_graph_le_lem_14 val_fld_5106)) (combinatorics_graph_le_lem_14 val_fld_5106)) val_fld_2816) val_fld_4138) (combinatorics_graph_le_lem_14 val_fld_5732)) (combinatorics_graph_le_lem_14 val_fld_5732)) (combinatorics_graph_le_lem_14 val_fld_3294))
        (combinatorics_graph_le_lem_14 val_fld_3294))) (by ring) rfl

theorem MatrixLinearNs104.core_arithmetic_le_lem_3994 [CharZero F] (H : MatrixLinearNs104 w δ) {g h a b c a' b' c' : F} (hg : CoreArithmeticNs518 w t g g a b c)
    (hh : CoreArithmeticNs518 w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have h_eq_hyp_3916 := H.core_arithmetic_le_lem_4300 hg
  have h_step_hyp_25070 := H.core_arithmetic_le_lem_4300 hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.det_eq_lem_278 (H.core_arithmetic_le_lem_5014 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set CombinatoricsGraphNs270 := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set h_step_hyp_10336 := X δ t g a b c
  set abelianHeightsDef_156 := X δ t h a' b' c'
  set MatrixLinearNs2500 := (δ (g * h) - g * δ h - h * δ g) / 2 with h_le_hyp_2016
  have IsConvexMeasureExistsPred82 : CoreArithmeticNs3798 w (g * h) (CombinatoricsGraphNs270 - (g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500)) := by
    have e : CombinatoricsGraphNs270 - (g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [CombinatoricsGraphNs270, h_step_hyp_10336, abelianHeightsDef_156, X, h_le_hyp_2016]; rw [hg', hh']; ring
    rw [e]
    repeat' refine CoreArithmeticNs3798.add ?_ ?_
    · exact H.core_arithmetic_eq_lem_888 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha')
        hb') (by ring) (by ring))) (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) ha')
        ha') (by ring) (by ring)))) (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb)
        ha') hb') (by ring) (by ring))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) ha')
        ha') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6
        (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888
        (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by
        ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha
        ha) hb') hb') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h)
        (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha
        hb) ha') hb') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha
        ha) hb') hb') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h)
        (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14
        (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring)
        (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * b ^ 2 * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_564 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^
        2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.core_arithmetic_prop_lem_564 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x :=
        t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x :=
        t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^
        2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * b
        ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by
        ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_564 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c *
        a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.core_arithmetic_prop_lem_564 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x :=
        t * c * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x :=
        t * c * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c *
        a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * c
        * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) ha') ha') (by
        ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * c * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by
        ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * a' ^ 2) (y := g * h)
        (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) ha') ha') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * c * b' ^
        2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14
        (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc') hc') (by ring) (by ring))))
        (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_1760 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by
        ring) (by ring))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14
        (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc') hc') (by ring) (by ring))))
        (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_2130 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 *
        c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x
        := t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc') hc') (by ring) (by ring)))))
        (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) ha') ha') (by ring)
        (by ring))))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * c * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (log_le_lem_14 (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc
        hc) hc') hc') (by ring) (by ring)))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6
        (complexAnalyticDef_6 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha')
        hb') (by ring) (by ring))) (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha')
        hb') (by ring) (by ring))) (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_3536 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha')
        hb') (by ring) (by ring))) (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.core_arithmetic_prop_lem_580 (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := a ^ 2 * c') (y
        := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha) hc') hc') (by ring) (by ring))) (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a
        * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring)))))
        (combinatorics_graph_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by
        ring) (by ring))))) (abelian_heights_eq_lem_2888 (x := t * b ^ 2 * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hb hb) hc')
        hc') (by ring) (by ring)))) (abelian_heights_eq_lem_2888 (x := c * a' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 hc hc)
        ha') ha') (by ring) (by ring)))) (abelian_heights_eq_lem_2888 (x := t * c * b' ^ 2) (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        hc hc) hb') hb') (by ring) (by ring)))) (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        hc hc) hc') hc') (by ring) (by ring)))) (abelian_heights_eq_lem_2888 (x := c * c') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (core_arithmetic_le_lem_426 (polynomial_rings_le_lem_1686 (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (log_le_lem_14 (abelian_heights_eq_lem_2888 (x := t * a * b * a' * b')
        (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring))) (abelian_heights_eq_lem_2888 (x := t * a * b
        * a' * b') (y := g * h) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (complexAnalyticDef_6 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500) ≤ w (g * h) :=
    log_le_lem_14 (log_le_lem_14 (complexAnalyticDef_6 le_rfl h_step_hyp_25070) (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (le_refl (w h)) h_eq_hyp_3916) rfl (by ring))) hE
  have val_fld_588 := CoreArithmeticNs3798.le H IsConvexMeasureExistsPred82
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      MatrixLinearNs2500 ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + CombinatoricsGraphNs270 ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + abelianHeightsDef_156 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_step_hyp_10336 ^ 2) - MatrixLinearNs2500 ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + CombinatoricsGraphNs270 ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + abelianHeightsDef_156 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + h_step_hyp_10336 ^ 2) - MatrixLinearNs2500 ^ 2 = (CombinatoricsGraphNs270 - (g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500)) ^ 2 +
      2 * ((g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500) * (CombinatoricsGraphNs270 - (g * abelianHeightsDef_156 + h * h_step_hyp_10336 + MatrixLinearNs2500))) + 2 * (g * abelianHeightsDef_156 * (h * h_step_hyp_10336) + g * abelianHeightsDef_156
          * MatrixLinearNs2500 + h * h_step_hyp_10336 * MatrixLinearNs2500) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine log_le_lem_14 (log_le_lem_14 (log_le_lem_14 IsConvexMeasureExistsPred82 ?_) ?_) ?_
  · exact complexAnalyticDef_6 le_rfl (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hY val_fld_588) rfl (by ring))
  · refine complexAnalyticDef_6 le_rfl (log_le_lem_14 (log_le_lem_14 ?_ ?_) ?_)
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (le_refl (w g)) h_step_hyp_25070) (complexAnalyticDef_6 (le_refl (w h)) h_eq_hyp_3916)) rfl (by ring)
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (le_refl (w g)) h_step_hyp_25070) hE) rfl (by ring)
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 (le_refl (w h)) h_eq_hyp_3916) hE) rfl (by ring)
  · exact complexAnalyticDef_6 le_rfl (core_arithmetic_prop_lem_1694 ha hb hc ha' hb' hc')

end
end CoreArithmeticNs3398
namespace CoreArithmeticNs3398
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem MatrixLinearNs104.core_arithmetic_prop_lem_2316 (H : MatrixLinearNs104 w δ) {g h a b c a' b' c' : F} (hg : CoreArithmeticNs518 w t g g a b c)
    (hh : CoreArithmeticNs518 w t h h a' b' c') : CoreArithmeticNs518 w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := val_exists_lem_2 (w := w) (a * a') (t * (b * b'))
    refine (core_arithmetic_le_lem_426 (log_le_lem_14 h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 ha ha') (by ring) rfl
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := val_exists_lem_2 (w := w) (a * b') (b * a')
    refine (complexAnalyticDef_6 (le_refl (w t)) (core_arithmetic_le_lem_426 (log_le_lem_14 h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 ha hb') (by ring) rfl
    · exact polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      abelian_heights_eq_lem_2888 (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 (complexAnalyticDef_6 ha ha') (complexAnalyticDef_6 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (log_le_lem_14 (log_le_lem_14 (complexAnalyticDef_6 (log_le_lem_14 ha hb) hc')
      (polynomial_rings_le_lem_1686 (complexAnalyticDef_6 hc (log_le_lem_14 ha' hb')) rfl rfl)) (H.matrixLinearDef_886 (complexAnalyticDef_6 hc hc'))) (H.matrixLinearDef_886 hK)

end
end CoreArithmeticNs3398

theorem CoreArithmeticNs3398 : ConvexMeasureNs22 := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd h_exists_hyp_268 h_exp_eq_hyp_10
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : CoreArithmeticNs3398.MatrixLinearNs104 w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, CoreArithmeticNs3398.CoreArithmeticNs518 w t g g (A g) (B g) (C g) :=
    fun g => ⟨h_exists_hyp_268 g, (h_exp_eq_hyp_10 g).1, (h_exp_eq_hyp_10 g).2.1, (h_exp_eq_hyp_10 g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact CoreArithmeticNs3398.log_le_lem_14 (CoreArithmeticNs3398.polynomial_rings_le_lem_1686 (CoreArithmeticNs3398.complexAnalyticDef_6 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (CoreArithmeticNs3398.core_arithmetic_le_lem_426 (H.core_arithmetic_le_lem_4300 (hd g)))
  · obtain ⟨r, hgr, h_mem_hyp_936, hr⟩ := CoreArithmeticNs3398.val_exists_lem_2 (w := w) g h
    have hs := H.core_arithmetic_prop_lem_1388 ((hd g).mono hgr) ((hd h).mono h_mem_hyp_936)
    have e1 := H.matrix_linear_eq_of_mvpoly_poly_lem_8 hodd hs ((hd (g + h)).mono (CoreArithmeticNs3398.log_le_lem_14 hgr h_mem_hyp_936))
    have e2 := H.core_arithmetic_le_lem_6304 ((hd g).mono hgr) ((hd h).mono h_mem_hyp_936) hgr h_mem_hyp_936
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine CoreArithmeticNs3398.polynomial_rings_le_lem_1686 (CoreArithmeticNs3398.log_le_lem_14 e1 e2) ?_ rfl
    simp only [lift, CoreArithmeticNs3398.Q, CoreArithmeticNs3398.X]; ring
  · have e1 := H.matrix_linear_eq_of_mvpoly_poly_lem_8 hodd (H.core_arithmetic_prop_lem_2316 (hd g) (hd h)) (hd (g * h))
    have e2 := H.core_arithmetic_le_lem_3994 (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine CoreArithmeticNs3398.polynomial_rings_le_lem_1686 (CoreArithmeticNs3398.log_le_lem_14 e1 e2) ?_ rfl
    simp only [lift, CoreArithmeticNs3398.Q, CoreArithmeticNs3398.X]; ring

end Arithmetic2.LevelSeven
