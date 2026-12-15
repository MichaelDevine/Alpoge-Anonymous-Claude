import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs468AbsLt554
import Proofs.AbelianHeights.AbelianHeightsNs342AbsLe816

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

theorem abelian_heights_prop_lem_396 (l : ℂ) (hl : IsAlgebraic ℚ l) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hT : n • T = 0) (val_fld_2864 : T ≠ 0) :
    IsAlgebraic ℚ (wittSubspaceDef_1026 T) := by
  by_contra hx
  set R : Subring ℂ := (integralClosure ℚ ℂ).toSubring with hR
  have hxR : wittSubspaceDef_1026 T ∉ R := by
    intro hm
    exact hx (isAlgebraic_iff_isIntegral.mpr hm)
  obtain ⟨V, h_subset_hyp_124, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  have h_le_hyp_14946 : l ∈ V := h_subset_hyp_124 (show l ∈ integralClosure ℚ ℂ from isAlgebraic_iff_isIntegral.mp hl)
  have hnR : ((n : ℂ)) ∈ V := h_subset_hyp_124 (show (n : ℂ) ∈ integralClosure ℚ ℂ from
    (integralClosure ℚ ℂ).natCast_mem n)
  have core_arithmetic_le_lem_1142 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_le_hyp_13910 : ((n : ℂ))⁻¹ ∈ V := h_subset_hyp_124 (show ((n : ℂ))⁻¹ ∈ integralClosure ℚ ℂ by
    have : ((n : ℂ))⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _)
  let u : Vˣ := ⟨⟨n, hnR⟩, ⟨_, h_le_hyp_13910⟩, by ext; simp [core_arithmetic_le_lem_1142], by ext; simp [core_arithmetic_le_lem_1142]⟩
  have h_eq_hyp_8526 : V.valuation (n : ℂ) = 1 := V.valuation_unit u
  have h_step_hyp_914 : V.valuation l ≤ 1 := (V.valuation_le_one_iff l).mpr h_le_hyp_14946
  have h := AbelianHeightsNs446.C.abelian_heights_ne_zero_lem_62 ℂ V.ValueGroup V.valuation l h_ne_zero_hyp_608 val_fld_1682 T n hn hT val_fld_2864
  rw [h_eq_hyp_8526, one_pow, mul_one, max_eq_left h_step_hyp_914] at h
  exact hxV ((V.valuation_le_one_iff _).mp h)

section ArtinGaloisNs3152

variable (l r s m : ℂ)

theorem abelian_heights_eq_lem_2182 (x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 ε L c : ℂ)
    (hQ : ∀ t, (L * t + c) ^ 2 - (t - r) ^ 2 * (t - s) = -((t - x1) * (t - core_arithmetic_le_lem_5742) * (t - core_arithmetic_le_lem_5916)))
    (hm : m ^ 2 = r - s) (hε : ε ^ 2 = m ^ 2) :
    (L * x1 + c - ε * (x1 - r)) * (L * core_arithmetic_le_lem_5742 + c - ε * (core_arithmetic_le_lem_5742 - r)) * (L * core_arithmetic_le_lem_5916 + c - ε * (core_arithmetic_le_lem_5916 - r)) =
      (L * r + c) ^ 3 := by
  by_cases hα : L - ε = 0
  · have hL : L = ε := by linear_combination hα
    rw [hL]; ring
  · obtain ⟨α, hα'⟩ : ∃ α, α = L - ε := ⟨_, rfl⟩
    have hα0 : α ≠ 0 := by rw [hα']; exact hα
    obtain ⟨t0, matrix_linear_exists_lem_1318⟩ : ∃ t0, t0 = -(c + ε * r) / α := ⟨_, rfl⟩
    have hc : c = -α * t0 - ε * r := by rw [matrix_linear_exists_lem_1318]; field_simp; ring
    have hL : L = α + ε := by rw [hα']; ring
    subst hc hL
    have h0 := hQ t0
    have key : (t0 - x1) * (t0 - core_arithmetic_le_lem_5742) * (t0 - core_arithmetic_le_lem_5916) = (t0 - r) ^ 3 := by
      linear_combination h0 - (t0 - r) ^ 2 * hε - (t0 - r) ^ 2 * hm
    linear_combination (-α ^ 3) * key

variable (h_step_hyp_44570 : ∀ x : ℂ, x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x = (x - r) ^ 2 * (x - s))
  (hd : 3 * r ^ 2 + 2 * polynomial_rings_le_lem_2 l * r + l = 0) (hm : m ^ 2 = r - s)

include h_step_hyp_44570 in
theorem matrix_linear_eq_lem_2558 {x y : ℂ} (h : (CoreArithmeticNs2748 l).toAffine.Equation x y) : y ^ 2 = (x - r) ^ 2 * (x - s) := by
  rw [equation_iff] at h
  simp only [CoreArithmeticNs2748] at h
  rw [← h_step_hyp_44570]; linear_combination h

include h_step_hyp_44570 hd hm in
theorem abelian_heights_ne_zero_lem_150 {x y : ℂ} (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y) (ε : ℂ) (hε : ε ^ 2 = m ^ 2) :
    y + ε * (x - r) ≠ 0 := by
  intro h0
  have he := matrix_linear_eq_lem_2558 l r s h_step_hyp_44570 h.1
  have hy : y = -ε * (x - r) := by linear_combination h0
  rw [hy] at he
  have hx3 : (x - r) ^ 3 = 0 := by linear_combination (-1 : ℂ) * he + (x - r) ^ 2 * hε + (x - r) ^ 2 * hm
  have hx : x = r := by have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp hx3; linear_combination this
  rw [hx, sub_self, mul_zero] at hy
  rw [hx, hy] at h
  have := (abelian_heights_ne_zero_lem_84 l r h).2
  apply this
  simp only [polynomial_rings_le_lem_2] at hd
  linear_combination hd

def absDef_44 : (CoreArithmeticNs2748 l).toAffine.Point → ℂ
  | .zero => 1
  | .some x y _ => (y - m * (x - r)) / (y + m * (x - r))

include h_step_hyp_44570 hd hm in
theorem complex_analytic_eq_lem_464 (P Q : (CoreArithmeticNs2748 l).toAffine.Point) :
    absDef_44 l r m (P + Q) = absDef_44 l r m P * absDef_44 l r m Q := by
  have hm' : (-m) ^ 2 = m ^ 2 := by ring
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show absDef_44 l r m (0 + Q) = absDef_44 l r m 0 * absDef_44 l r m Q
    rw [zero_add]; show _ = 1 * _; rw [one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show absDef_44 l r m (_ + 0) = _ * absDef_44 l r m 0
    rw [add_zero]; show _ = _ * 1; rw [mul_one]
  have d1 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h₁ m rfl
  have n1 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h₁ (-m) hm'
  have d2 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h₂ m rfl
  have polynomial_rings_not_lem_24 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h₂ (-m) hm'
  by_cases hxy : x₁ = x₂ ∧ y₁ = (CoreArithmeticNs2748 l).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    obtain ⟨rfl, hy⟩ := hxy
    simp only [negY, CoreArithmeticNs2748, zero_mul, sub_zero] at hy
    subst hy
    simp only [absDef_44]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d1 d2)]
    ring
  · rw [Point.add_some hxy]
    have h3 := nonsingular_add h₁ h₂ hxy
    have d3 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h3 m rfl
    have convexMeasureDef_106 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h3 (-m) hm'
    have hQ := fun t => congrArg (Polynomial.eval t) (addPolynomial_slope h₁.1 h₂.1 hxy)
    have hy2 : y₂ = (CoreArithmeticNs2748 l).toAffine.slope x₁ x₂ y₁ y₂ * (x₂ - x₁) + y₁ := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ (CoreArithmeticNs2748 l).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
        rw [← hx, ← this]; ring
      · rw [slope_of_X_ne hx]
        have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp; ring
    simp only [absDef_44]
    generalize (CoreArithmeticNs2748 l).toAffine.slope x₁ x₂ y₁ y₂ = L at d3 convexMeasureDef_106 hQ hy2 ⊢
    have h_eq_hyp_7082 : (CoreArithmeticNs2748 l).toAffine.addY x₁ x₂ y₁ L =
        -(L * ((CoreArithmeticNs2748 l).toAffine.addX x₁ x₂ L - x₁) + y₁) := by
      simp only [addY, negY, negAddY]
      simp only [CoreArithmeticNs2748]; ring
    rw [h_eq_hyp_7082] at d3 convexMeasureDef_106 ⊢
    generalize (CoreArithmeticNs2748 l).toAffine.addX x₁ x₂ L = x₃ at d3 convexMeasureDef_106 hQ ⊢
    have hQ' : ∀ t, (L * t + (y₁ - L * x₁)) ^ 2 - (t - r) ^ 2 * (t - s) =
        -((t - x₁) * (t - x₂) * (t - x₃)) := by
      intro t
      have := hQ t
      simp only [addPolynomial_eq, Cubic.toPoly, CoreArithmeticNs2748, eval_neg, eval_add, eval_mul, eval_pow,
        eval_C, eval_X, eval_sub] at this
      rw [← h_step_hyp_44570]
      linear_combination this
    have Pm := abelian_heights_eq_lem_2182 r s m x₁ x₂ x₃ m L (y₁ - L * x₁) hQ' hm rfl
    have MatrixLinearNs2128 := abelian_heights_eq_lem_2182 r s m x₁ x₂ x₃ (-m) L (y₁ - L * x₁) hQ' hm hm'
    rw [div_mul_div_comm, div_eq_div_iff d3 (mul_ne_zero d1 d2), hy2]
    linear_combination Pm - MatrixLinearNs2128

include h_step_hyp_44570 hd hm in
theorem abelian_heights_eq_lem_1806 (P : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ) :
    absDef_44 l r m (n • P) = absDef_44 l r m P ^ n := by
  induction n with
  | zero => simp [absDef_44]
  | succ k ih => rw [succ_nsmul, complex_analytic_eq_lem_464 l r s m h_step_hyp_44570 hd hm, ih, pow_succ]

include h_step_hyp_44570 hd hm in
theorem abelian_heights_prop_lem_338 (hm0 : m ≠ 0) (matrix_linear_mem_lem_2736 : IsAlgebraic ℚ m) (hsa : IsAlgebraic ℚ s)
    (h_le_hyp_518 : IsAlgebraic ℚ r)
    (x y : ℂ) (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y)
    (hT : addOrderOf (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point) ≠ 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  set n := addOrderOf (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point)
  have hn : 0 < n := Nat.pos_of_ne_zero hT
  have h_le_hyp_8126 := addOrderOf_nsmul_eq_zero (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point)
  have hc := abelian_heights_eq_lem_1806 l r s m h_step_hyp_44570 hd hm (Point.some x y h) n
  rw [h_le_hyp_8126] at hc
  simp only [absDef_44] at hc
  set u := (y - m * (x - r)) / (y + m * (x - r)) with hu
  have core_arithmetic_eq_lem_3242 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h m rfl
  have hn1 := abelian_heights_ne_zero_lem_150 l r s m h_step_hyp_44570 hd hm h (-m) (by ring)
  have hua : IsAlgebraic ℚ u := by
    refine ⟨X ^ n - C 1, X_pow_sub_C_ne_zero hn 1, ?_⟩
    simp [← hc]
  have he := matrix_linear_eq_lem_2558 l r s h_step_hyp_44570 h.1
  have hX : x - r ≠ 0 := by
    intro h0
    rw [h0] at core_arithmetic_eq_lem_3242 he
    have : y = 0 := by simpa using he
    apply core_arithmetic_eq_lem_3242; rw [this]; ring
  set t := y / (x - r) with ht
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, div_eq_one_iff_eq core_arithmetic_eq_lem_3242] at h1
    apply hm0
    have : 2 * m * (x - r) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · exact absurd h2 hX
  have htu : t = m * (1 + u) / (1 - u) := by
    generalize hD : y + m * (x - r) = D at core_arithmetic_eq_lem_3242 hu
    have e1 : 1 - u = (2 * m * (x - r)) / D := by
      rw [hu, eq_div_iff core_arithmetic_eq_lem_3242, sub_mul, div_mul_cancel₀ _ core_arithmetic_eq_lem_3242, one_mul, ← hD]; ring
    have e2 : 1 + u = (2 * y) / D := by
      rw [hu, eq_div_iff core_arithmetic_eq_lem_3242, add_mul, div_mul_cancel₀ _ core_arithmetic_eq_lem_3242, one_mul, ← hD]; ring
    rw [e1, e2, ht]
    field_simp
  have hxt : x = t ^ 2 + s := by
    rw [ht, div_pow, he]
    field_simp
    ring
  have polynomial_rings_le_lem_1006 : y = t * (x - r) := by rw [ht]; field_simp
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have core_arithmetic_prop_lem_2528 : t ∈ algebraicClosure ℚ ℂ := by
    rw [htu]
    have hu' := (mem u).mp hua
    have hm' := (mem m).mp matrix_linear_mem_lem_2736
    exact div_mem (mul_mem hm' (add_mem (one_mem _) hu')) (sub_mem (one_mem _) hu')
  have hxa : x ∈ algebraicClosure ℚ ℂ := by
    rw [hxt]; exact add_mem (pow_mem core_arithmetic_prop_lem_2528 2) ((mem s).mp hsa)
  have hra : r ∈ algebraicClosure ℚ ℂ := (mem r).mp h_le_hyp_518
  refine ⟨(mem x).mpr hxa, (mem y).mpr ?_⟩
  rw [polynomial_rings_le_lem_1006]; exact mul_mem core_arithmetic_prop_lem_2528 (sub_mem hxa hra)

end ArtinGaloisNs3152

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

theorem abelian_heights_iff_lem_138 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsNeZeroPred90 := by
  intro l hl x y h hT
  have mem : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ := fun z =>
    (mem_algebraicClosure_iff).symm
  have zeta_lseries_eq_lem_74 : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have polynomial_rings_mem_lem_68 : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  by_cases h_ne_zero_hyp_608 : l = 0
  · subst h_ne_zero_hyp_608
    have hI : IsAlgebraic ℚ Complex.I :=
      ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero (by norm_num) 1, by simp [Complex.I_sq]⟩
    exact abelian_heights_prop_lem_338 0 0 1 Complex.I (fun z => by simp only [polynomial_rings_le_lem_2]; ring) (by simp [polynomial_rings_le_lem_2])
      (by rw [Complex.I_sq]; ring) Complex.I_ne_zero hI zeta_lseries_eq_lem_74 polynomial_rings_mem_lem_68 x y h hT
  by_cases val_fld_1682 : l = 1
  · subst val_fld_1682
    exact abelian_heights_prop_lem_338 1 1 0 1 (fun z => by simp only [polynomial_rings_le_lem_2]; ring) (by simp only [polynomial_rings_le_lem_2]; norm_num)
      (by norm_num) one_ne_zero zeta_lseries_eq_lem_74 polynomial_rings_mem_lem_68 zeta_lseries_eq_lem_74 x y h hT
  have hn : 0 < addOrderOf (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point) := Nat.pos_of_ne_zero hT
  have hx := abelian_heights_prop_lem_396 l hl h_ne_zero_hyp_608 val_fld_1682 (Point.some x y h) _ hn
    (addOrderOf_nsmul_eq_zero _) (by simp)
  change IsAlgebraic ℚ x at hx
  refine ⟨hx, ?_⟩
  have he := h.1
  rw [equation_iff] at he
  simp only [CoreArithmeticNs2748] at he
  have hy2 : y ^ 2 ∈ algebraicClosure ℚ ℂ := by
    have e : y ^ 2 = x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x := by linear_combination he
    have hxA := (mem x).mp hx
    have h_step_hyp_25724 := (mem l).mp hl
    have matrix_linear_eq_lem_2406 : polynomial_rings_le_lem_2 l ∈ algebraicClosure ℚ ℂ := by
      simp only [polynomial_rings_le_lem_2]; exact neg_mem (add_mem (one_mem _) h_step_hyp_25724)
    rw [e]
    exact add_mem (add_mem (pow_mem hxA 3) (mul_mem matrix_linear_eq_lem_2406 (pow_mem hxA 2))) (mul_mem h_step_hyp_25724 hxA)
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) ((mem _).mpr hy2)

end AbelianHeightsNs446.MatrixLinearNs1640
