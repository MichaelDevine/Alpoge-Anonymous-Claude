module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808

@[expose] public section

open Set

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526
variable {P : Type}

theorem core_arithmetic_le_lem_2786 (F : LogPlacedTensorCost P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q) (h : F.d x v = p + q)
    (z : P) : (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp : 0 ≤ p := h₁ ▸ F.tensor_liouville_eq_zero_lem_14 _ _
  have hq : 0 ≤ q := h₂ ▸ F.tensor_liouville_eq_zero_lem_14 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.combinatoricsGraphDef_36 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring

structure CoreArithmeticNs8 (F : LogPlacedTensorCost P) (L : ℝ) (A B C D : P) : Prop where
  matrixLinearDef_184 : F.d A B = L
  complexAnalyticDef_134 : F.d B C = L
  cd : F.d C D = L
  artin_galois_eq_lem_276 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  IsMvpolyPolyCardExistsPred10 : F.d B D ^ 2 = 2 * L ^ 2

theorem core_arithmetic_prop_lem_1616 (F : LogPlacedTensorCost P) {L : ℝ} {A B C D : P} (matrixLinearDef_184 : F.d A B ≤ L) (complexAnalyticDef_134 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (artin_galois_eq_lem_276 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) : CoreArithmeticNs8 F L A B C D := by
  have hL : 0 ≤ L := (F.tensor_liouville_eq_zero_lem_14 _ _).trans matrixLinearDef_184
  have hq := F.convexMeasureDef_116 A B C D
  have hs : 8 * L ^ 2 ≤ (F.d A C + F.d B D) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.tensor_liouville_eq_zero_lem_14 _ _) matrixLinearDef_184 2
  have h2 := pow_le_pow_left₀ (F.tensor_liouville_eq_zero_lem_14 _ _) complexAnalyticDef_134 2
  have h3 := pow_le_pow_left₀ (F.tensor_liouville_eq_zero_lem_14 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.tensor_liouville_eq_zero_lem_14 _ _) artin_galois_eq_lem_276 2
  have hd : (F.d A C - F.d B D) ^ 2 ≤ 0 := by nlinarith
  have he : F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side : ∀ {s : ℝ}, 0 ≤ s → s ≤ L → L ^ 2 ≤ s ^ 2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.tensor_liouville_eq_zero_lem_14 _ _) matrixLinearDef_184 ?_, side (F.tensor_liouville_eq_zero_lem_14 _ _) complexAnalyticDef_134 ?_, side (F.tensor_liouville_eq_zero_lem_14 _ _) cd ?_,
    side (F.tensor_liouville_eq_zero_lem_14 _ _) artin_galois_eq_lem_276 ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith

namespace CoreArithmeticNs8
variable {F : LogPlacedTensorCost P} {G : ConvexMeasureNs1390 P} {L : ℝ} {A B C D : P}

theorem tensor_liouville_le_lem_6 (h : CoreArithmeticNs8 F L A B C D) : 0 ≤ L := h.matrixLinearDef_184 ▸ F.tensor_liouville_eq_zero_lem_14 _ _

theorem core_arithmetic_prop_lem_40 (h : CoreArithmeticNs8 F L A B C D) : CoreArithmeticNs8 F L B C D A :=
  ⟨h.complexAnalyticDef_134, h.cd, h.artin_galois_eq_lem_276, h.matrixLinearDef_184, h.IsMvpolyPolyCardExistsPred10, F.log_card_ne_zero_lem A C ▸ h.ac⟩

theorem matrix_linear_eq_lem_214 (h : CoreArithmeticNs8 F L A B C D) : CoreArithmeticNs8 F L B A D C :=
  ⟨F.log_card_ne_zero_lem A B ▸ h.matrixLinearDef_184, F.log_card_ne_zero_lem D A ▸ h.artin_galois_eq_lem_276, F.log_card_ne_zero_lem C D ▸ h.cd, F.log_card_ne_zero_lem B C ▸ h.complexAnalyticDef_134, h.IsMvpolyPolyCardExistsPred10, h.ac⟩

theorem core_arithmetic_le_lem_3630 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) : L ^ 2 / 2 ≤ G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B ^ 2 := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.prop_fld_1826 A C _ hr
  have hD := G.combinatoricsGraphDef_36 hr h₁ h₂ D
  have ht := G.tensor_liouville_le_lem_212 B (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) D
  rw [G.log_card_ne_zero_lem A D, h.artin_galois_eq_lem_276, h.cd, h.ac] at hD
  rw [G.log_card_ne_zero_lem B (G.polynomial_rings_eq_lem_2166 A C (1 / 2))] at ht
  have := pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) ht 2
  rw [h.IsMvpolyPolyCardExistsPred10] at this
  nlinarith [sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B - G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) D)]

theorem core_arithmetic_le_lem_1100 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) B := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.tensor_liouville_le_lem_6
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.tensor_liouville_eq_zero_lem_14 _ _
  have he : 0 < G.d A C := by
    refine (G.tensor_liouville_eq_zero_lem_14 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁ : G.d (G.polynomial_rings_eq_lem_2166 A C t) (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) = (1 / 2 - t) * G.d A C := by
    rw [G.abs_eq_lem_808 A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := core_arithmetic_le_lem_2786 G.toLogPlacedTensorCost e₁ (G.prop_fld_1826 A C _ hr).2 (by rw [(G.prop_fld_1826 A C t ht).2]; ring) B
  rw [G.log_card_ne_zero_lem C B, h.complexAnalyticDef_134] at key
  have hm := mul_le_mul_of_nonneg_left h.core_arithmetic_le_lem_3630 (show 0 ≤ 1 - t by linarith)
  have artin_galois_eq_lem_4406 : (1 - t) * G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B ^ 2 ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) B ^ 2 / 2 + (1 / 2 - t) * L ^ 2 -
      (1 / 2 - t) * (1 - t) * G.d A C ^ 2 / 2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at artin_galois_eq_lem_4406
  refine le_of_sq_le_sq ?_ (G.tensor_liouville_eq_zero_lem_14 _ _)
  nlinarith [sq_nonneg (t * L)]

theorem core_arithmetic_le_lem_1192 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r) (h₁ : G.d A u = r * L)
    (h₂ : G.d u B = (1 - r) * L) : L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.tensor_liouville_le_lem_6
  have key : ∀ t, 0 < t → t ≤ 1 / 2 → L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := fun t h0 h1 => by
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0.le, by linarith⟩
    have core_arithmetic_mem_lem_832 := G.combinatoricsGraphDef_36 ht (G.prop_fld_1826 A C t ht).1 (G.prop_fld_1826 A C t ht).2 u
    have matrix_linear_mem_lem_1702 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 A C t) u B
    have hB := h.core_arithmetic_le_lem_1100 h0.le h1
    rw [h₁, h.ac, G.log_card_ne_zero_lem C u] at core_arithmetic_mem_lem_832
    have hu : (r - t) * L ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < 2 * L ^ 2 + 1 := by positivity
  refine (key (min (1 / 2) (ε / (2 * L ^ 2 + 1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith

theorem core_arithmetic_le_lem_162 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1) (z₁ : G.d A z = r * L)
    (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L) (tensorLiouvilleDef_56 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have hz := h.matrix_linear_eq_lem_214.core_arithmetic_le_lem_1192 (u := z) (r := 1 - r) (by linarith) (G.log_card_ne_zero_lem z B ▸ z₂)
    (by rw [G.log_card_ne_zero_lem, z₁]; ring)
  have hu := h.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_le_lem_1192 (u := u) (r := 1 - r) (by linarith) (G.log_card_ne_zero_lem u C ▸ tensorLiouvilleDef_56)
    (by rw [G.log_card_ne_zero_lem, u₁]; ring)
  have hq := G.convexMeasureDef_116 A z u D
  rw [z₁, G.log_card_ne_zero_lem u D, u₁, h.artin_galois_eq_lem_276, G.log_card_ne_zero_lem A u] at hq
  refine le_of_sq_le_sq ?_ (G.tensor_liouville_eq_zero_lem_14 _ _)
  nlinarith

end CoreArithmeticNs8

end CoreArithmeticNs2526

end PlacedTensorLiouville
