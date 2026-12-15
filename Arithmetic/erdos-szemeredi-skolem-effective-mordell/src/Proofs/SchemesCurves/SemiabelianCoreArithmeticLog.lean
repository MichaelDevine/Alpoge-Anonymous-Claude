import Proofs.SchemesCurves.SemiabelianMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace SchemesCurvesNs724

open Polynomial

variable {F : Type} [Field F]

lemma core_arithmetic_prop_of_log_abs_lem {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

lemma polynomial_rings_prop_of_mvpoly_poly_lem_2 {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a + b) < 1 :=
  v.map_add_lt ha hb

lemma polynomial_rings_prop_of_mvpoly_poly_lem_4 {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_2 ha (by rwa [Valuation.map_neg])

lemma core_arithmetic_le_lem_6626 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

lemma schemes_curves_le_lem_80 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact core_arithmetic_le_lem_6626 ha (by rwa [Valuation.map_neg])

lemma combinatorics_graph_eq_lem_206 {v : Valuation F ℝ≥0} {a : F} (ha : v a ≤ 1) (k : ℕ) : v (a ^ k) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

lemma core_arithmetic_le_lem_102 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

lemma polynomial_rings_le_of_coeff_lem_6 {v : Valuation F ℝ≥0} (q : F[X]) (d : ℕ) (IsPolyCoeffNatDegLePred6 : q.natDegree ≤ d)
    (hc : ∀ i, v (q.coeff i) ≤ 1) (hd : v (q.coeff d) = 1) {z : F} (hz : q.eval z = 0) :
    v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : v z ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6), Finset.sum_range_succ] at hz
  have htop : v (q.coeff d * z ^ d) = v z ^ d := by rw [map_mul, hd, one_mul, map_pow]
  have h_prod_mem_hyp_4 : v (∑ i ∈ Finset.range d, q.coeff i * z ^ i) < v (q.coeff d * z ^ d) := by
    rw [htop]
    refine Valuation.map_sum_lt v hpos fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i) * v z ^ i ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right v h_prod_mem_hyp_4
  rw [hz, map_zero, htop] at this
  exact hpos this.symm

lemma schemes_curves_le_lem_158 {v : Valuation F ℝ≥0} {z b c : F} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : z ^ 2 + b * z + c = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v (b * z + c) ≤ v z := by
    refine (v.map_add _ _).trans (max_le ?_ (hc.trans hlt.le))
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hb
  have h2 : v (z ^ 2) = v (b * z + c) := by
    rw [show z ^ 2 = -(b * z + c) by linear_combination h, Valuation.map_neg]
  rw [map_pow] at h2
  have h3 : v z < v z ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hlt) hlt
  exact absurd (h2 ▸ h1) (not_le.mpr h3)

def pp {R : Type*} [CommRing R] (a1 A2 MatrixLinearNs2338 MatrixLinearNs224 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * a1 * MatrixLinearNs224 - (a1 ^ 2 + 4 * A2) ^ 2 * A2 * MatrixLinearNs2338
    - 8 * a1 * (2 * MatrixLinearNs224 + a1 * MatrixLinearNs2338) ^ 2 - 27 * MatrixLinearNs2338 ^ 3
    + 9 * (a1 ^ 2 + 4 * A2) * (2 * MatrixLinearNs224 + a1 * MatrixLinearNs2338) * MatrixLinearNs2338

def primeDef {R : Type*} [CommRing R] (a1 A2 MatrixLinearNs2338 MatrixLinearNs224 : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * MatrixLinearNs224 - 16 * (2 * MatrixLinearNs224 + a1 * MatrixLinearNs2338) ^ 2

lemma schemes_curves_eq_lem_932 {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Δ = (2 * y + W.a₁ * x + W.a₃) *
        pp W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        primeDef W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, pp, primeDef]
  linear_combination (-(-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 3
    - 216 * (2 * y + W.a₁ * x + W.a₃) ^ 2
    - 432 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - y ^ 2 - W.a₁ * x * y - W.a₃ * y)
    + 36 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x))
      * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)))) * h

lemma schemes_curves_le_lem_20 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (pp a b c d) ≤ 1 := by
  have e : v.integer.subtype (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      pp a b c d := by
    simp only [pp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma schemes_curves_le_lem_92 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (primeDef a b c d) ≤ 1 := by
  have e : v.integer.subtype (primeDef (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      primeDef a b c d := by
    simp only [primeDef, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (primeDef (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma core_arithmetic_le_lem_4066 (v : Valuation F ℝ≥0) (k : ℤ) : v (algebraMap ℤ F k) ≤ 1 := by
  rw [eq_intCast]
  exact intCast_mem v.integer k

lemma schemes_curves_le_lem_440 [DecidableEq F] (hN : Corollaries.AbelianHeightsStruct104) {v : Valuation F ℝ≥0}
    (W : WeierstrassCurve ℤ) (n : ℕ) (hn : v (n : F) = 1) {x y : F}
    (h : (W.baseChange F).toAffine.Nonsingular x y) (hP : n • Affine.Point.some x y h = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hP' : (n : ℤ) • Affine.Point.some x y h = 0 := by rw [natCast_zsmul]; exact hP
  have h0 := ((hN F (W.baseChange F) x y h n).1).1 (by convert hP')
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq] at h0
  have hx : v x ≤ 1 := by
    refine polynomial_rings_le_of_coeff_lem_6 (((W.ΨSq n).map (algebraMap ℤ F))) ((n : ℤ).natAbs ^ 2 - 1)
      ((Polynomial.natDegree_map_le).trans (W.natDegree_ΨSq_le n)) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]; exact core_arithmetic_le_lem_4066 v _
    · rw [Polynomial.coeff_map, WeierstrassCurve.coeff_ΨSq]
      simp [hn]
    · exact h0
  refine ⟨hx, ?_⟩
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := core_arithmetic_le_lem_4066 v
  refine schemes_curves_le_lem_158 (b := (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
    (c := -(x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x
      + (W.baseChange F).a₆)) (core_arithmetic_le_lem_6626 (core_arithmetic_le_lem_102 (ha _) hx) (ha _)) ?_ (by linear_combination heq)
  rw [Valuation.map_neg]
  exact core_arithmetic_le_lem_6626 (core_arithmetic_le_lem_6626 (core_arithmetic_le_lem_6626 (combinatorics_graph_eq_lem_206 hx 3) (core_arithmetic_le_lem_102 (ha _) (combinatorics_graph_eq_lem_206 hx 2)))
    (core_arithmetic_le_lem_102 (ha _) hx)) (ha _)

end SchemesCurvesNs724

theorem SchemesCurvesNs724 : IsSchemesCurvesEqPred200 := by
  intro hN F _ _ v W n x y x' y' h h' hΔ hn hP
  refine ⟨SchemesCurvesNs724.schemes_curves_le_lem_440 hN W n hn h hP, fun hP' hdx hdy => ?_⟩
  obtain ⟨hx, hy⟩ := SchemesCurvesNs724.schemes_curves_le_lem_440 hN W n hn h hP
  obtain ⟨hx', hy'⟩ := SchemesCurvesNs724.schemes_curves_le_lem_440 hN W n hn h' hP'
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := SchemesCurvesNs724.core_arithmetic_le_lem_4066 v
  have h1 : v (W.baseChange F).a₁ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]; exact ha _
  have h2 : v (W.baseChange F).a₂ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]; exact ha _
  have h3 : v (W.baseChange F).a₃ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]; exact ha _
  have h4 : v (W.baseChange F).a₄ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]; exact ha _
  by_contra coeff_ne_zero_of_val_lem
  have hxy : ¬(x = x' ∧
      y = (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y')) := by
    rw [WeierstrassCurve.Affine.negY_negY]
    exact fun e => coeff_ne_zero_of_val_lem ⟨e.1.symm, e.2.symm⟩
  have hsum : n • Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h
      ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h') hxy) = 0 := by
    rw [← Affine.Point.add_some hxy (h₁ := h)
        (h₂ := (WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h'),
      ← Affine.Point.neg_some h', smul_add, smul_neg, hP, hP',
      neg_zero, add_zero]
  have hx3 := (SchemesCurvesNs724.schemes_curves_le_lem_440 hN W n hn _ hsum).1
  set ℓ := (W.baseChange F).toAffine.slope x x' y ((W.baseChange F).toAffine.negY x' y') with h_step_hyp_52982
  have hℓ : v ℓ ≤ 1 := by
    refine SchemesCurvesNs724.schemes_curves_le_lem_158 (b := (W.baseChange F).a₁)
      (c := -((W.baseChange F).toAffine.addX x x' ℓ + (W.baseChange F).a₂ + x + x')) h1 ?_ ?_
    · rw [Valuation.map_neg]
      exact SchemesCurvesNs724.core_arithmetic_le_lem_6626 (SchemesCurvesNs724.core_arithmetic_le_lem_6626
        (SchemesCurvesNs724.core_arithmetic_le_lem_6626 hx3 h2) hx) hx'
    · simp only [WeierstrassCurve.Affine.addX]
      ring
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have heq' := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
  have h_step_hyp_47216 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 ∧
      v (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
        - (W.baseChange F).a₁ * y) < 1 := by
    have h_mem_hyp_1130 : v (x - x') < 1 := by rwa [Valuation.map_sub_swap]
    by_cases hX : x = x'
    · have h_ne_zero_hyp_1830 : y ≠ y' := fun e => coeff_ne_zero_of_val_lem ⟨hX.symm, e.symm⟩
      have h_step_hyp_45174 : y = (W.baseChange F).toAffine.negY x' y' :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 h'.1 hX).resolve_left h_ne_zero_hyp_1830
      have val_fld_2980 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ = -(y' - y) := by
        simp only [WeierstrassCurve.Affine.negY] at h_step_hyp_45174
        linear_combination h_step_hyp_45174 + (W.baseChange F).a₁ * hX
      have h_le_hyp_13608 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rwa [val_fld_2980, Valuation.map_neg]
      have h_coeff_ne_zero_hyp_16 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ ≠ 0 := by
        rw [val_fld_2980, neg_ne_zero, sub_ne_zero]
        exact fun e => h_ne_zero_hyp_1830 e.symm
      have h_step_hyp_18182 : y ≠ (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y') := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact h_ne_zero_hyp_1830
      have polynomial_rings_eq_lem_5442 := WeierstrassCurve.Affine.slope_of_Y_ne hX h_step_hyp_18182
      rw [← h_step_hyp_52982] at polynomial_rings_eq_lem_5442
      have hden : y - (W.baseChange F).toAffine.negY x y =
          2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ := by
        simp only [WeierstrassCurve.Affine.negY]; ring
      rw [hden] at polynomial_rings_eq_lem_5442
      have val_fld_5760 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y =
            ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) := by
        rw [polynomial_rings_eq_lem_5442, div_mul_cancel₀ _ h_coeff_ne_zero_hyp_16]
      exact ⟨h_le_hyp_13608, by rw [val_fld_5760]; exact SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem hℓ h_le_hyp_13608⟩
    · have hd : x - x' ≠ 0 := sub_ne_zero.mpr hX
      have polynomial_rings_eq_lem_5442 := WeierstrassCurve.Affine.slope_of_X_ne (W := (W.baseChange F).toAffine)
        (y₁ := y) (y₂ := (W.baseChange F).toAffine.negY x' y') hX
      rw [← h_step_hyp_52982] at polynomial_rings_eq_lem_5442
      have hl : ℓ * (x - x') = y - (W.baseChange F).toAffine.negY x' y' := by
        rw [polynomial_rings_eq_lem_5442, div_mul_cancel₀ _ hd]
      have h_step_hyp_26576 : (W.baseChange F).toAffine.negY x' y' = y + ℓ * (x' - x) := by
        linear_combination hl
      have h_eq_hyp_9088 := (WeierstrassCurve.Affine.equation_iff _ _).mp
        ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h').1
      rw [h_step_hyp_26576] at h_eq_hyp_9088
      simp only [WeierstrassCurve.Affine.negY] at hl
      have val_fld_2980 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ =
          ℓ * (x - x') - (y' - y) - (W.baseChange F).a₁ * (x' - x) := by
        linear_combination -hl
      have h_le_hyp_13608 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rw [val_fld_2980]
        exact SchemesCurvesNs724.polynomial_rings_prop_of_mvpoly_poly_lem_4 (SchemesCurvesNs724.polynomial_rings_prop_of_mvpoly_poly_lem_4
          (SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem hℓ h_mem_hyp_1130) hdy) (SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem h1 hdx)
      have h_eq_hyp_322 : (x' - x) * (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y - ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          - (x' - x) * (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂))
          = 0 := by
        linear_combination heq - h_eq_hyp_9088
      have val_fld_5760 := (mul_eq_zero.mp h_eq_hyp_322).resolve_left (sub_ne_zero.mpr (Ne.symm hX))
      have h_step_hyp_51858 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y = ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          + (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂)
            * (x' - x) := by
        linear_combination val_fld_5760
      refine ⟨h_le_hyp_13608, ?_⟩
      rw [h_step_hyp_51858]
      refine SchemesCurvesNs724.polynomial_rings_prop_of_mvpoly_poly_lem_2 (SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem hℓ h_le_hyp_13608)
        (SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem ?_ hdx)
      have h_eq_hyp_4680 : v (3 * x) ≤ 1 :=
        SchemesCurvesNs724.core_arithmetic_le_lem_102 (by simpa using SchemesCurvesNs724.core_arithmetic_le_lem_4066 v 3) hx
      exact SchemesCurvesNs724.schemes_curves_le_lem_80 (SchemesCurvesNs724.schemes_curves_le_lem_80 (SchemesCurvesNs724.schemes_curves_le_lem_80
        (SchemesCurvesNs724.core_arithmetic_le_lem_6626 (SchemesCurvesNs724.combinatorics_graph_eq_lem_206 hℓ 2)
          (SchemesCurvesNs724.core_arithmetic_le_lem_102 h1 hℓ)) h_eq_hyp_4680) (SchemesCurvesNs724.schemes_curves_le_lem_80 hx' hx)) h2
  have hD := SchemesCurvesNs724.schemes_curves_eq_lem_932 (W.baseChange F) x y heq
  have h_step_hyp_55418 : (W.baseChange F).Δ = algebraMap ℤ F W.Δ := WeierstrassCurve.map_Δ _ _
  rw [h_step_hyp_55418, eq_intCast] at hD
  have hA2 : v ((W.baseChange F).a₂ + 3 * x) ≤ 1 := SchemesCurvesNs724.core_arithmetic_le_lem_6626 h2
    (SchemesCurvesNs724.core_arithmetic_le_lem_102 (by simpa using SchemesCurvesNs724.core_arithmetic_le_lem_4066 v 3) hx)
  have hpp := SchemesCurvesNs724.schemes_curves_le_lem_20 h1 hA2 h_step_hyp_47216.1.le h_step_hyp_47216.2.le
  have h_step_hyp_62604 := SchemesCurvesNs724.schemes_curves_le_lem_92 h1 hA2 h_step_hyp_47216.1.le h_step_hyp_47216.2.le
  have hlt : v ((W.Δ : ℤ) : F) < 1 := by
    rw [hD]
    refine SchemesCurvesNs724.polynomial_rings_prop_of_mvpoly_poly_lem_2 ?_ ?_
    · rw [mul_comm]
      exact SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem hpp h_step_hyp_47216.1
    · rw [mul_comm]
      exact SchemesCurvesNs724.core_arithmetic_prop_of_log_abs_lem h_step_hyp_62604 h_step_hyp_47216.2
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt

end Arithmetic2.AbelianHeights.Semiabelian
