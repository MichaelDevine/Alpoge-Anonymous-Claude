import Proofs.CoreArithmetic.CoreArithmeticNs862Mem48

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven ArtinGaloisNs780

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def IsMatrixLinearExistsPred212 : List F := [1, absSumAbsDef u 0, absSumAbsDef u 1, absSumAbsDef u 2, CoreArithmeticNs3660 E u, absSumAbsDef u 0 * absDef_14 E u ^ 7, coreArithmeticDef_610 u * coreArithmeticDef_378 E u ^ 4, coreArithmeticDef_610 u * MatrixLinearNs332 E u θ ^ 4,
  MatrixLinearNs2444 E u θ η δ, IsSubmoduleIffPred42 E u θ η δ 1, absSumAbsDef u 0 * coreArithmeticDef_1412 E u θ η δ ^ 4, absSumAbsDef u 0 * coreArithmeticDef_730 E u 0 3 ^ 8, absSumAbsDef u 0 * CoreArithmeticNs820 E u δ ^ 8,
  coreArithmeticDef_730 E u 1 3 * coreArithmeticDef_730 E u 0 3 ^ 2 / 56, MatrixLinearNs332 E u θ - coreArithmeticDef_730 E u 1 3 * coreArithmeticDef_730 E u 0 3 ^ 2 / 56,
  -coreArithmeticDef_2554 E u θ η δ * coreArithmeticDef_730 E u 0 3 ^ 2 / 56, coreArithmeticDef_1412 E u θ η δ - -coreArithmeticDef_2554 E u θ η δ * coreArithmeticDef_730 E u 0 3 ^ 2 / 56,
  δ (absSumAbsDef u 0) / absSumAbsDef u 0 * coreArithmeticDef_730 E u 1 3, δ (absSumAbsDef u 1) / absSumAbsDef u 1 * coreArithmeticDef_730 E u 0 3, δ (absSumAbsDef u 1) / absSumAbsDef u 1,
  coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u * coreArithmeticDef_730 E u 1 3, coreArithmeticDef_730 E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure MatrixLinearNs2330 : Prop extends PolynomialRingsNs280 E u θ η where
  IsConvexMeasureEqPred148 : ∀ g ∈ O, E g ∈ O
  mvpoly_poly_det_exists_lem_2 : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → absSumAbsDef u i ∈ O ∧ (absSumAbsDef u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  val_mem_lem_44 : (7 : F)⁻¹ ∈ O
variable (h : MatrixLinearNs2330 E u θ η δ O)
include h
omit [CharZero F] in
theorem MatrixLinearNs2330.all : ∀ i, i ≠ 0 → coreArithmeticDef_730 E u i 3 ∈ O ∧ E (coreArithmeticDef_730 E u i 3) ∈ O ∧ core_arithmetic_eq_lem_10620 E u θ η δ i 3 ∈ O ∧ δ (absSumAbsDef u i) / absSumAbsDef u i ∈ O :=
  fun i hi => by
    have a : coreArithmeticDef_730 E u i 3 ∈ O := by
      rw [← h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922, artinGaloisDef_26, div_eq_mul_inv]; exact mul_mem (h.IsConvexMeasureEqPred148 _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.IsConvexMeasureEqPred148 _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.mvpoly_poly_det_exists_lem_2 _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.mvpoly_poly_det_exists_lem_2 _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem MatrixLinearNs2330.coreArithmeticDef_610 : ∃ r ∈ O, coreArithmeticDef_610 u = absSumAbsDef u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [CoreArithmeticNs862.coreArithmeticDef_610]; ring⟩
theorem MatrixLinearNs2330.IsAbsPropPred2 : ∃ β ∈ O, ∃ β' ∈ O, MatrixLinearNs332 E u θ = coreArithmeticDef_730 E u 1 3 * (E (coreArithmeticDef_730 E u 0 3) + coreArithmeticDef_730 E u 0 3 ^ 2 / 7) + β * coreArithmeticDef_730 E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.val_mem_lem_44
  exact ⟨12 * 7⁻¹ * coreArithmeticDef_730 E u 1 3 * (θ 0 - θ 3) - E (coreArithmeticDef_730 E u 1 3) - coreArithmeticDef_730 E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * coreArithmeticDef_730 E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [MatrixLinearNs332, coreArithmeticDef_378, matrix_linear_le_of_matrix_lem_2, mvpolyPolyIdealDef_138]; ring⟩
omit [CharZero F] in
theorem MatrixLinearNs2330.core_arithmetic_le_lem_14 : CoreArithmeticNs3660 E u ∈ O ∧ coreArithmeticDef_2554 E u θ η δ ∈ O ∧ ((CoreArithmeticNs3660 E u)⁻¹ ∈ O → IsSubmoduleIffPred42 E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : coreArithmeticDef_2554 E u θ η δ ∈ O := by rw [coreArithmeticDef_2554]; vr
  exact ⟨by rw [CoreArithmeticNs3660, matrix_linear_le_of_matrix_lem_2]; vr, this, fun _ => by rw [IsSubmoduleIffPred42, div_eq_mul_inv (coreArithmeticDef_2554 E u θ η δ)]; vr⟩
theorem MatrixLinearNs2330.absDef_186 (M0 : CoreArithmeticNs3660 E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (absDef_14 E u) = absDef_14 E u * r + r')
    (h0 : δ (absSumAbsDef u 0) / absSumAbsDef u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      coreArithmeticDef_1412 E u θ η δ = -coreArithmeticDef_2554 E u θ η δ * (E (coreArithmeticDef_730 E u 0 3) + coreArithmeticDef_730 E u 0 3 ^ 2 / 7) + β * coreArithmeticDef_730 E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.core_arithmetic_le_lem_14
  have := h.val_mem_lem_44
  obtain ⟨n, hn⟩ : ∃ n, n = r * CoreArithmeticNs3660 E u - (core_arithmetic_eq_lem_10620 E u θ η δ 1 3 * E (coreArithmeticDef_730 E u 2 3) - core_arithmetic_eq_lem_10620 E u θ η δ 2 3 * E (coreArithmeticDef_730 E u 1 3)) +
    CoreArithmeticNs3660 E u * (δ (absSumAbsDef u 0) / absSumAbsDef u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - coreArithmeticDef_2554 E u θ η δ * (coreArithmeticDef_730 E u 2 3 - coreArithmeticDef_730 E u 1 3) * 7⁻¹, by vr, (coreArithmeticDef_730 E u 2 3 - coreArithmeticDef_730 E u 1 3) * n +
    coreArithmeticDef_2554 E u θ η δ * (E (coreArithmeticDef_730 E u 1 3) - E (coreArithmeticDef_730 E u 2 3)) + r' * CoreArithmeticNs3660 E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (coreArithmeticDef_2554 E u θ η δ) M0
  rw [coreArithmeticDef_1412, IsSubmoduleIffPred42, MatrixLinearNs2444, e, hn]
  generalize coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u = ρ at e1
  simp only [coreArithmeticDef_2554, matrix_linear_le_of_matrix_lem_2, absDef_14, map_add, map_sub] at e1 ⊢
  linear_combination -(coreArithmeticDef_730 E u 0 3 - coreArithmeticDef_730 E u 1 3 + coreArithmeticDef_730 E u 2 3) * coreArithmeticDef_730 E u 0 3 / 7 * e1
theorem MatrixLinearNs2330.ncard_supp_eq_zero_of_lin_indep_lem (h0 : absSumAbsDef u 0 ∈ O ∧ (absSumAbsDef u 0)⁻¹ ∈ O) : absSumAbsDef u 0 * absDef_14 E u ^ 7 ∈ O ∧ CoreArithmeticNs862.coreArithmeticDef_610 u * coreArithmeticDef_378 E u ^ 4 ∈ O ∧
    CoreArithmeticNs862.coreArithmeticDef_610 u * MatrixLinearNs332 E u θ ^ 4 ∈ O ∧ MatrixLinearNs2444 E u θ η δ ∈ O ∧ (CoreArithmeticNs3660 E u ≠ 0 → absSumAbsDef u 0 * coreArithmeticDef_1412 E u θ η δ ^ 4 ∈ O) ∧
    absSumAbsDef u 0 * coreArithmeticDef_730 E u 0 3 ^ 8 ∈ O ∧ absSumAbsDef u 0 * CoreArithmeticNs820 E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.core_arithmetic_le_lem_14
  obtain ⟨r, _, e⟩ := h.coreArithmeticDef_610
  obtain ⟨b, _, b', _, e'⟩ := h.IsAbsPropPred2
  have := h.val_mem_lem_44; have := h0.1
  have c : coreArithmeticDef_730 E u 0 3 ∈ O := by rw [← h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922, artinGaloisDef_26, div_eq_mul_inv]; exact mul_mem (h.IsConvexMeasureEqPred148 _ h0.1) h0.2
  have x : δ (absSumAbsDef u 0) / absSumAbsDef u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.mvpoly_poly_det_exists_lem_2 _ h0.1) h0.2
  have g : absDef_14 E u ∈ O := by rw [absDef_14]; vr
  have := h.IsConvexMeasureEqPred148 _ c; have := h.IsConvexMeasureEqPred148 _ g; have dg := h.mvpoly_poly_det_exists_lem_2 _ g
  refine ⟨by vr, by rw [e, coreArithmeticDef_378, matrix_linear_le_of_matrix_lem_2]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [MatrixLinearNs2444, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2]; vr, fun M0 => ?_, by vr,
    by rw [CoreArithmeticNs820]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.absDef_186 M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem matrix_linear_prop_of_mvpoly_poly_lem_14 {w v : Valuation F Γ} {t : F} {Y : Γ} (core_arithmetic_eq_lem_15176 : Place K v) (ht : IsPolynomialRingsIffPred48 (v t) = 1)
    (h : MatrixLinearNs2330 E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : IsPolynomialRingsIffPred48 (v (absSumAbsDef u 0)) = (8 : ℕ))
    (core_arithmetic_eq_lem_9302 : ∀ x ∈ IsMatrixLinearExistsPred212 E u θ η δ, ∀ y ∈ IsMatrixLinearExistsPred212 E u θ η δ, v y < v x → w y < w x) (h_eq_hyp_8952 : v (CoreArithmeticNs3660 E u) = 1) (va : v (coreArithmeticDef_730 E u 1 3) = 1)
    (polynomial_rings_eq_of_mvpoly_poly_lem_408 : v (absSumAbsDef u 0 * coreArithmeticDef_1412 E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (core_arithmetic_eq_lem_12950 : w (CoreArithmeticNs3660 E u) = 1) (coreArithmeticDef_1110 : w (coreArithmeticDef_730 E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (absSumAbsDef u 0 * MatrixLinearNs332 E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (IsSubmoduleIffPred42 E u θ η δ 1) ≤ Y)
    (matrix_eq_zero_lem_168 : w (absSumAbsDef u 0 * CoreArithmeticNs820 E u δ ^ 8) < w 2 ^ 8) : w (absSumAbsDef u 0 * coreArithmeticDef_1412 E u θ η δ ^ 4) < Y ^ 4 := by
  have matrixLinearDef_936 := h.toPolynomialRingsNs280.matrixLinearDef_936 0
  have M0 : CoreArithmeticNs3660 E u ≠ 0 := fun z => by simpa [z] using h_eq_hyp_8952
  have x0 : δ (absSumAbsDef u 0) / absSumAbsDef u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 matrixLinearDef_936))]; exact hd _
  obtain ⟨r, hr, e⟩ := prime_exists_lem_40 (hd (absDef_14 E u))
  obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, e1⟩ := h.absDef_186 M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', matrix_linear_eq_lem_12938, e2⟩ := h.IsAbsPropPred2
  have l1 := (lead core_arithmetic_eq_lem_15176 ht h.IsConvexMeasureEqPred148 matrixLinearDef_936 hm (neg_mem h.core_arithmetic_le_lem_14.2.1) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (by rwa [h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922]) (by omega)).2.2 rfl (Or.inr polynomial_rings_eq_of_mvpoly_poly_lem_408)
  have sqrtNormIntegralDef := (lead (X := MatrixLinearNs332 E u θ) core_arithmetic_eq_lem_15176 ht h.IsConvexMeasureEqPred148 matrixLinearDef_936 hm va.le c1 matrix_linear_eq_lem_12938 (by rwa [h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922]) (by omega)).2.2 rfl
  rw [h.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922] at l1 sqrtNormIntegralDef
  replace sqrtNormIntegralDef := sqrtNormIntegralDef (Or.inl (by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_408, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have abelianHeightsDef_260 := w.map_eq_of_sub_lt (core_arithmetic_eq_lem_9302 _ (by simp [IsMatrixLinearExistsPred212]) _ (by simp [IsMatrixLinearExistsPred212]) l1.1)
  have complexAnalyticDef_38 := w.map_eq_of_sub_lt (core_arithmetic_eq_lem_9302 _ (by simp [IsMatrixLinearExistsPred212]) _ (by simp [IsMatrixLinearExistsPred212]) sqrtNormIntegralDef.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have h_step_hyp_27800 : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      core_arithmetic_eq_lem_12712 (x := 7) h2 w.map_one (core_arithmetic_le_lem_5160 (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * coreArithmeticDef_730 E u 0 3 ^ 2 / 56) → w (absSumAbsDef u 0 * X ^ 4) * w 2 ^ 12 =
      w (absSumAbsDef u 0 * coreArithmeticDef_730 E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← h_step_hyp_27800]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ abelianHeightsDef_260
  have s2 := (sz _ _ complexAnalyticDef_38).ge.trans (mul_le_mul' hz le_rfl)
  rw [coreArithmeticDef_1110, one_pow, mul_one] at s2
  have coreArithmeticDef_1016 : w (-coreArithmeticDef_2554 E u θ η δ) = w (coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u * coreArithmeticDef_730 E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, core_arithmetic_eq_lem_12950, coreArithmeticDef_1110, div_one, mul_one]
  have IsPolynomialRingsExistsPred146 : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-coreArithmeticDef_2554 E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left IsPolynomialRingsExistsPred146 (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have linear_recurrence_eq_lem_486 : w (δ (absSumAbsDef u 1) / absSumAbsDef u 1) = w (coreArithmeticDef_2554 E u θ η δ / CoreArithmeticNs3660 E u * coreArithmeticDef_730 E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq coreArithmeticDef_1016))
    have linear_recurrence_eq_lem_500 : v (δ (absSumAbsDef u 1) / absSumAbsDef u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (core_arithmetic_eq_lem_9302 _ (by simp [IsMatrixLinearExistsPred212]) _ (by simp [IsMatrixLinearExistsPred212]) (by
        rwa [map_mul, map_div₀ v (coreArithmeticDef_2554 E u θ η δ), h_eq_hyp_8952, va, ← Valuation.map_neg v (coreArithmeticDef_2554 E u θ η δ), l1.2.1, div_one, mul_one])).ne linear_recurrence_eq_lem_486)
    have linear_recurrence_eq_lem_320 : w (CoreArithmeticNs820 E u δ) = w (δ (absSumAbsDef u 1) / absSumAbsDef u 1 * coreArithmeticDef_730 E u 0 3) :=
      w.map_sub_eq_of_lt_right (core_arithmetic_eq_lem_9302 _ (by simp [IsMatrixLinearExistsPred212]) _ (by simp [IsMatrixLinearExistsPred212]) (by
        rw [map_mul, map_mul, va, linear_recurrence_eq_lem_500, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, linear_recurrence_eq_lem_320, map_mul, linear_recurrence_eq_lem_486, ← coreArithmeticDef_1016, mul_pow, mul_left_comm, ← map_pow w (coreArithmeticDef_730 E u 0 3), ← map_mul] at matrix_eq_zero_lem_168
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left matrix_eq_zero_lem_168 (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem core_arithmetic_exists_lem_940 {κ : Type} [Field κ] {G : PolynomialRingsNs712 κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have matrix_linear_eq_lem_12938 := (ht 2).1
  have z0 := PolynomialRingsNs712.core_arithmetic_ne_zero_lem_128 hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, mvpolyPolyDef_862⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have matrix_linear_mem_lem_1776 : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, PolynomialRingsNs712.tensor_liouville_prop_lem_2 (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [matrix_linear_mem_lem_1776] using c d
    obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, mvpolyPolyDef_862 + a * mvpolyPolyMvpolyDef_202, map_mul, map_pow, matrix_linear_mem_lem_1776, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (PolynomialRingsNs712.tensor_liouville_prop_lem_2 (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have matrix_linear_eq_lem_4104 : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c matrix_linear_eq_lem_4104
  have := key 0
  rw [matrix_linear_eq_lem_4104] at this mvpolyPolyDef_862
  rw [a0] at mvpolyPolyDef_862
  exact P0 (by linear_combination mvpolyPolyDef_862 + z ^ 4 * this)

end Arithmetic2.CoreArithmeticNs862
