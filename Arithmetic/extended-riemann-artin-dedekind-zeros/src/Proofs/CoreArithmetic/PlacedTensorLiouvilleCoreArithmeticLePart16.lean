module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbsEq808Part2

@[expose] public section

open Set

namespace PlacedTensorLiouville

namespace CoreArithmeticNs2526
variable {P : Type}

theorem core_arithmetic_le_lem_2786 (F : LogPlacedTensorCost P) {x c v : P} {p q : ℝ} (h₁ : F.d x c = p) (h₂ : F.d c v = q)
    (h : F.d x v = p + q) (z : P) :
    (p + q) * F.d c z ^ 2 ≤ q * F.d x z ^ 2 + p * F.d v z ^ 2 - p * q * (p + q) := by
  have hp := h₁ ▸ F.tensor_liouville_eq_zero_lem_14 x c
  have hq := h₂ ▸ F.tensor_liouville_eq_zero_lem_14 c v
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := by linarith
    obtain rfl : q = 0 := by linarith
    simp
  have hr : p / (p + q) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by linarith) h0.le⟩
  have k := F.combinatoricsGraphDef_36 (c := c) hr (by rw [h, h₁, div_mul_cancel₀ _ h0.ne'])
    (by rw [h, h₂]; field_simp; ring) z
  rw [h] at k
  calc _ ≤ (p + q) * _ := mul_le_mul_of_nonneg_left k h0.le
    _ = _ := by field_simp; ring

structure CoreArithmeticNs8 (F : LogPlacedTensorCost P) (L : ℝ) (A B C D : P) : Prop where
  matrixLinearDef_184 : F.d A B = L
  complexAnalyticDef_134 : F.d B C = L
  cd : F.d C D = L
  artin_galois_eq_lem_276 : F.d D A = L
  ac : F.d A C ^ 2 = 2 * L ^ 2
  IsMvpolyPolyCardExistsPred10 : F.d B D ^ 2 = 2 * L ^ 2

theorem core_arithmetic_prop_lem_1616 (F : LogPlacedTensorCost P) {L : ℝ} {A B C D : P} (matrixLinearDef_184 : F.d A B ≤ L) (complexAnalyticDef_134 : F.d B C ≤ L)
    (cd : F.d C D ≤ L) (artin_galois_eq_lem_276 : F.d D A ≤ L) (h : 2 * √2 * L ≤ F.d A C + F.d B D) :
    CoreArithmeticNs8 F L A B C D := by
  have q := F.convexMeasureDef_116 A B C D
  have n := F.tensor_liouville_eq_zero_lem_14
  have hL := (n A B).trans matrixLinearDef_184
  have h_dvd_hyp_98 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h_dvd_hyp_98
  have s : ∀ {a b : P}, F.d a b ≤ L → F.d a b ^ 2 ≤ L ^ 2 := fun h => pow_le_pow_left₀ (n _ _) h 2
  have := s matrixLinearDef_184; have := s complexAnalyticDef_134; have := s cd; have := s artin_galois_eq_lem_276
  have e : F.d A C = F.d B D := by nlinarith [sq_nonneg (F.d A C - F.d B D)]
  have ac : F.d A C ^ 2 = 2 * L ^ 2 := by rw [← e] at h_dvd_hyp_98 q; nlinarith
  have t : ∀ {a b : P}, F.d a b ≤ L → L ^ 2 ≤ F.d a b ^ 2 → F.d a b = L :=
    fun {a b} h h' => le_antisymm h (by nlinarith [n a b])
  exact ⟨t matrixLinearDef_184 (by nlinarith), t complexAnalyticDef_134 (by nlinarith), t cd (by nlinarith), t artin_galois_eq_lem_276 (by nlinarith), ac,
    e ▸ ac⟩

namespace CoreArithmeticNs8
variable {F : LogPlacedTensorCost P} {G : ConvexMeasureNs1390 P} {L : ℝ} {A B C D : P}

theorem tensor_liouville_le_lem_6 (h : CoreArithmeticNs8 F L A B C D) : 0 ≤ L := h.matrixLinearDef_184 ▸ F.tensor_liouville_eq_zero_lem_14 A B

theorem core_arithmetic_prop_lem_40 (h : CoreArithmeticNs8 F L A B C D) : CoreArithmeticNs8 F L B C D A :=
  ⟨h.complexAnalyticDef_134, h.cd, h.artin_galois_eq_lem_276, h.matrixLinearDef_184, h.IsMvpolyPolyCardExistsPred10, F.log_card_ne_zero_lem A C ▸ h.ac⟩

theorem matrix_linear_eq_lem_214 (h : CoreArithmeticNs8 F L A B C D) : CoreArithmeticNs8 F L B A D C :=
  ⟨F.log_card_ne_zero_lem A B ▸ h.matrixLinearDef_184, F.log_card_ne_zero_lem D A ▸ h.artin_galois_eq_lem_276, F.log_card_ne_zero_lem C D ▸ h.cd, F.log_card_ne_zero_lem B C ▸ h.complexAnalyticDef_134, h.IsMvpolyPolyCardExistsPred10, h.ac⟩

private theorem artinGaloisDef_8 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem core_arithmetic_le_lem_3630 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) : L ^ 2 / 2 ≤ G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B ^ 2 := by
  obtain ⟨h₁, h₂⟩ := G.prop_fld_1826 A C _ artinGaloisDef_8
  have k := G.combinatoricsGraphDef_36 artinGaloisDef_8 h₁ h₂ D
  rw [G.log_card_ne_zero_lem A D, h.artin_galois_eq_lem_276, h.cd, h.ac] at k
  have t := pow_le_pow_left₀ (G.tensor_liouville_eq_zero_lem_14 _ _) (G.tensor_liouville_le_lem_212 B (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) D) 2
  rw [h.IsMvpolyPolyCardExistsPred10, G.log_card_ne_zero_lem B] at t
  nlinarith [sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B - G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) D)]

theorem core_arithmetic_le_lem_1100 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    (1 - t) * L ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) B := by
  rcases h.tensor_liouville_le_lem_6.eq_or_lt with hL | hL
  · rw [← hL, mul_zero]; exact G.tensor_liouville_eq_zero_lem_14 _ _
  have hs : 0 < G.d A C := by nlinarith [h.ac, G.tensor_liouville_eq_zero_lem_14 A C]
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have e := G.abs_eq_lem_808 A C ht artinGaloisDef_8
  rw [abs_of_nonpos (by linarith)] at e
  have k := core_arithmetic_le_lem_2786 G.toLogPlacedTensorCost e (G.prop_fld_1826 A C _ artinGaloisDef_8).2 (by rw [(G.prop_fld_1826 A C t ht).2]; ring) B
  rw [G.log_card_ne_zero_lem C B, h.complexAnalyticDef_134] at k
  have k' : (1 - t) * G.d (G.polynomial_rings_eq_lem_2166 A C (1 / 2)) B ^ 2 ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) B ^ 2 / 2
      + (1 / 2 - t) * L ^ 2 - (1 / 2 - t) * (1 - t) * (G.d A C ^ 2 / 2) :=
    le_of_mul_le_mul_left (by linarith) hs
  rw [h.ac] at k'
  have := mul_le_mul_of_nonneg_left h.core_arithmetic_le_lem_3630 (by linarith : (0 : ℝ) ≤ 1 - t)
  have : ((1 - t) * L) ^ 2 ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) B ^ 2 := by nlinarith [sq_nonneg (t * L)]
  nlinarith [G.tensor_liouville_eq_zero_lem_14 (G.polynomial_rings_eq_lem_2166 A C t) B, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hL.le]

theorem core_arithmetic_le_lem_1192 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {u : P} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : G.d A u = r * L) (h₂ : G.d u B = (1 - r) * L) :
    L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 := by
  have hL := h.tensor_liouville_le_lem_6
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      L ^ 2 * ((1 - r) ^ 2 + 1) ≤ G.d u C ^ 2 + t * (2 * L ^ 2) := by
    intro t t0 t1
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, by linarith⟩
    obtain ⟨e₁, e₂⟩ := G.prop_fld_1826 A C t ht
    have c := G.combinatoricsGraphDef_36 ht e₁ e₂ u
    rw [h₁, h.ac, G.log_card_ne_zero_lem C u] at c
    have det_eq_lem_342 := G.tensor_liouville_le_lem_212 (G.polynomial_rings_eq_lem_2166 A C t) u B
    rw [h₂] at det_eq_lem_342
    have w := mul_le_mul_of_nonneg_left (by linarith [h.core_arithmetic_le_lem_1100 t0.le t1] :
      (r - t) * L ≤ G.d (G.polynomial_rings_eq_lem_2166 A C t) u) (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith [sq_nonneg (G.d (G.polynomial_rings_eq_lem_2166 A C t) u - r * L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < 2 * L ^ 2 + 1 := by positivity
  have t0 : 0 < min (1 / 2) (ε / (2 * L ^ 2 + 1)) := lt_min (by norm_num) (div_pos hε hd)
  have := (le_div_iff₀ hd).1 (min_le_right (1 / 2 : ℝ) (ε / (2 * L ^ 2 + 1)))
  nlinarith [key _ t0 (min_le_left _ _)]

theorem core_arithmetic_le_lem_162 (h : CoreArithmeticNs8 G.toLogPlacedTensorCost L A B C D) {z u : P} {r : ℝ} (hr : r ≤ 1)
    (z₁ : G.d A z = r * L) (z₂ : G.d z B = (1 - r) * L) (u₁ : G.d D u = r * L)
    (tensorLiouvilleDef_56 : G.d u C = (1 - r) * L) : L ≤ G.d z u := by
  have c₁ := h.matrix_linear_eq_lem_214.core_arithmetic_le_lem_1192 (u := z) (r := 1 - r) (by linarith) (by rw [G.log_card_ne_zero_lem, z₂])
    (by rw [G.log_card_ne_zero_lem, z₁]; ring)
  have c₂ := h.core_arithmetic_prop_lem_40.core_arithmetic_prop_lem_40.core_arithmetic_le_lem_1192 (u := u) (r := 1 - r) (by linarith) (by rw [G.log_card_ne_zero_lem, tensorLiouvilleDef_56])
    (by rw [G.log_card_ne_zero_lem, u₁]; ring)
  have q := G.convexMeasureDef_116 A z u D
  rw [z₁, G.log_card_ne_zero_lem u D, u₁, h.artin_galois_eq_lem_276, G.log_card_ne_zero_lem A u] at q
  have : L ^ 2 ≤ G.d z u ^ 2 := by nlinarith
  nlinarith [G.tensor_liouville_eq_zero_lem_14 z u, h.tensor_liouville_le_lem_6]

end CoreArithmeticNs8

end CoreArithmeticNs2526

end PlacedTensorLiouville
